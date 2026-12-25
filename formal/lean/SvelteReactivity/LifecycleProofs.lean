/-
  Annex D.1: the lifecycle of effects (RunEffect with children and teardowns, CreateEffect,
  DestroyEffect, PauseEffect, ResumeEffect, SuspendOwnedEffects, ResumeOwnedEffects) and the
  flush keep the invariants of the machine.
-/
import SvelteReactivity.RunProofs
import SvelteReactivity.Lifecycle

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Folds over the children -/

theorem foldl_congr_map {α γ β : Type} (L : List γ) (l : List α) (φ : γ → α) (F : β → γ → β)
    (G : β → α → β) (b : β) (hl : L.map φ = l) (hF : ∀ a x, F a x = G a (φ x)) :
    L.foldl F b = l.foldl G b := by
  subst hl; rw [List.foldl_map]; congr; funext a x; exact hF a x

section
variable (g : Graph V)

theorem destroy_eq (e : Nat) (st : St V) :
    destroy g e st = destroyTail g e (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st) := by
  rw [destroy, destroyKids]
  congr 1
  apply foldl_congr_map (φ := fun x => x.1)
  · simp
  · intro a x; obtain ⟨c, hc⟩ := x; simp

theorem runEffect_eq (e : Nat) (st : St V) :
    runEffect g e st = if st.dead e = true then st else
      if (runBody g e st).exc = true then handleError g e (runBody g e st) else
      (children g e).foldl (fun a c => if a.exc = false ∧ a.dead e = false then
        createStep g (runEffect g c) c a else a) (runBody g e st) := by
  rw [runEffect]
  split
  · rfl
  · dsimp only
    split
    · rfl
    · apply foldl_congr_map (φ := fun x => x.1)
      · simp
      · intro a x; obtain ⟨c, hc⟩ := x; rfl

theorem pauseRec_eq (e : Nat) (st : St V) :
    pauseRec g e st = (children g e).foldl (fun a c => if g.kind c = .root then a else pauseRec g c a)
      { st with inert := fset st.inert e true } := by
  rw [pauseRec]
  apply foldl_congr_map (φ := fun x => x.1)
  · simp
  · intro a x; obtain ⟨c, hc⟩ := x; rfl

theorem resumeRec_eq (top e : Nat) (st : St V) :
    resumeRec g top e st = if e ≠ top ∧ st.paused e = true then st else
      (children g e).foldl (fun a c => resumeRec g top c a)
        (if st.inert e = true then
          (if (({ st with inert := fset st.inert e false } : St V).effStatus e ≠ .clean ∧
              ({ st with inert := fset st.inert e false } : St V).dead e = false ∧ e < g.nEff) then
            scheduleEffect { st with inert := fset st.inert e false } e .maybeDirty
          else { st with inert := fset st.inert e false })
         else st) := by
  rw [resumeRec]
  split
  · rfl
  · apply foldl_congr_map (φ := fun x => x.1)
    · simp
    · intro a x; obtain ⟨c, hc⟩ := x; rfl

/-! ### The invariant -/

/-- The invariant of the machine, relative to the effects `R` that a round will still visit:
  the invariants of the deriveds, of connection, of the schedule and of the effects, and the
  effects outside `0 .. nEff - 1` do not exist (sec-reactivity-invariant-consistency,
  sec-reactivity-invariant-no-lost-updates, sec-reactivity-effect-records). -/
def InvR (st : St V) (R : List Nat) : Prop :=
  Good g st.src st.ds ∧ ConnP NoP st.ds ∧ SchedInvR g st R ∧ EffGood g st ∧
  ∀ e, g.nEff ≤ e → st.dead e = true

/-- The invariant of the machine between operations (sec-reactivity-invariant-consistency,
  sec-reactivity-invariant-no-lost-updates). -/
def Inv (st : St V) : Prop := InvR g st []

/-- Two states that agree on everything that the invariant reads (the records of
  sec-reactivity-sources, sec-reactivity-derived-records and sec-reactivity-effect-records it
  constrains). -/
structure CoreEq (st st' : St V) : Prop where
  src : st'.src = st.src
  ds : st'.ds = st.ds
  effDeps : st'.effDeps = st.effDeps
  effStatus : st'.effStatus = st.effStatus
  effRan : st'.effRan = st.effRan
  sched : st'.sched = st.sched
  dead : st'.dead = st.dead
  inert : st'.inert = st.inert
  susp : st'.susp = st.susp
  failed : st'.failed = st.failed

theorem EffGoodX.of_eq {st st' : St V} {X : Nat → Prop} (h : EffGoodX g st X) (q : CoreEq st st') :
    EffGoodX g st' X :=
  h.of_eq' g q.src q.ds q.effDeps q.effStatus q.effRan q.dead q.susp

theorem EffGood.of_eq {st st' : St V} (h : EffGood g st) (q : CoreEq st st') : EffGood g st' := by
  have := EffGoodX.of_eq g h q
  show EffGoodX g st' (fun x => x ∈ st'.failed)
  rw [q.failed]; exact this

theorem InvR.of_eq {st st' : St V} {R : List Nat} (h : InvR g st R) (q : CoreEq st st') :
    InvR g st' R := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨?_, ?_, ?_, EffGood.of_eq g d q, ?_⟩
  · rw [q.src, q.ds]; exact a
  · rw [q.ds]; exact b
  · intro x hx hl
    have hl' : st.live x = true := by simpa [St.live, q.dead, q.inert] using hl
    have := c x (by rw [← q.effStatus]; exact hx) hl'
    rw [q.sched]; exact this
  · intro x hx; rw [q.dead]; exact e x hx

theorem InvR.mono {st : St V} {R R' : List Nat} (h : InvR g st R) (hR : ∀ x ∈ R, x ∈ R') :
    InvR g st R' :=
  ⟨h.1, h.2.1, fun x hx hl => let t := h.2.2.1 x hx hl; ⟨t.1, t.2.imp id (hR x)⟩, h.2.2.2⟩

theorem InvR.pop {st : St V} {R : List Nat} {e : Nat} (h : InvR g st (e :: R))
    (he : st.live e = false ∨ st.effStatus e = .clean) : InvR g st R := by
  refine ⟨h.1, h.2.1, fun x hx hl => ?_, h.2.2.2⟩
  obtain ⟨a, b⟩ := h.2.2.1 x hx hl
  refine ⟨a, b.imp id (fun m => ?_)⟩
  rcases List.mem_cons.mp m with m | m
  · subst m
    rcases he with he | he
    · rw [he] at hl; cases hl
    · exact absurd he hx
  · exact m

theorem set_invR {st : St V} {R : List Nat} (h : InvR g st R) (i : Nat) (v : V) :
    InvR g (set g st i v) R :=
  ⟨set_good g h.1 h.2.1 i v, set_connP g h.2.1 i v, set_schedR g h.2.2.1 i v,
   by show EffGoodX g (set g st i v) (fun x => x ∈ (set g st i v).failed)
      rw [set_failed]; exact set_effGood g h.1 h.2.1 h.2.2.2.1 i v,
   by rw [(set_life g st i v).1]; exact h.2.2.2.2⟩

/-- The records of the effects that teardowns and destructions do not change ([[Inert]],
  [[Deps]] and the run log; sec-runteardown, sec-destroyeffect). -/
def Recs (st st' : St V) : Prop :=
  st'.inert = st.inert ∧ st'.susp = st.susp ∧ st'.effDeps = st.effDeps ∧ st'.effRan = st.effRan ∧
  st'.log = st.log

theorem Recs.refl (st : St V) : Recs st st := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Recs.trans {st₁ st₂ st₃ : St V} (h₁ : Recs st₁ st₂) (h₂ : Recs st₂ st₃) : Recs st₁ st₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
   h₂.2.2.2.2.trans h₁.2.2.2.2⟩

/-! ### Teardowns -/

theorem runTd_ok {R : List Nat} : ∀ (p : Eff V) (st : St V), InvR g st R →
    InvR g (runTd g p st) R ∧ Recs st (runTd g p st) ∧ (runTd g p st).dead = st.dead ∧
    (runTd g p st).td = st.td ∧ (runTd g p st).ev = st.ev ∧ (runTd g p st).paused = st.paused
  | .done, st, h => ⟨h, Recs.refl st, rfl, rfl, rfl, rfl⟩
  | .read s k, st, h => by simp only [runTd]; exact runTd_ok _ st h
  | .readU s k, st, h => by simp only [runTd]; exact runTd_ok _ st h
  | .throw, st, h => ⟨h, Recs.refl st, rfl, rfl, rfl, rfl⟩
  | .write i v next, st, h => by
    simp only [runTd]
    obtain ⟨l1, l2, l3, l4, l5, _, l10, l11, l12⟩ := set_life g st i v
    have h1 : InvR g { set g st i v with
        tview := fset (set g st i v).tview i none } R :=
      (set_invR g h i v).of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨a, b, c, d, e', f⟩ := runTd_ok next _ h1
    exact ⟨a, Recs.trans (st₂ := { set g st i v with
        tview := fset (set g st i v).tview i none })
        ⟨l2, l4, l12, l11, set_log g st i v⟩ b, c.trans l1, d.trans l5, e'.trans l10, f.trans l3⟩

/-- The events that RunTeardown records (sec-runteardown: the teardown is called if there is
  one). -/
def tdEv (st : St V) (e : Nat) (d : Bool) : List Event :=
  match st.td e with
  | none => []
  | some _ => [.teardown e d]

theorem runTeardown_ok {R : List Nat} (d : Bool) (e : Nat) (st : St V) (h : InvR g st R) :
    InvR g (runTeardown g d e st) R ∧ Recs st (runTeardown g d e st) ∧
    (runTeardown g d e st).dead = st.dead ∧ (runTeardown g d e st).td = fset st.td e none ∧
    (runTeardown g d e st).paused = st.paused ∧ (runTeardown g d e st).ev = st.ev ++ tdEv st e d := by
  unfold runTeardown tdEv
  split
  · rename_i hn
    refine ⟨h, Recs.refl st, rfl, ?_, rfl, by simp [hn]⟩
    funext x
    by_cases hx : x = e
    · subst hx; simp [hn]
    · simp [fset_ne _ _ hx]
  · rename_i p hp
    have h1 : InvR g { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] } R :=
      h.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨a, b, c, d', e', f⟩ := runTd_ok g p _ h1
    exact ⟨a, Recs.trans (st₂ := { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] })
      (Recs.refl st) b, c, d', f, by rw [e', hp]⟩

/-! ### Destroying effects -/

theorem destroyTail_ok (hrm : g.Std) {R : List Nat} (e : Nat) (st : St V)
    (h : InvR g st R) (hde : st.dead e = false) :
    InvR g (destroyTail g e st) R ∧ Recs st (destroyTail g e st) ∧
    (destroyTail g e st).dead = fset st.dead e true ∧ (destroyTail g e st).paused = st.paused ∧
    (destroyTail g e st).td = fset st.td e none ∧
    (destroyTail g e st).ev = st.ev ++ tdEv st e true ++ [.destroy e] := by
  obtain ⟨hg, hc, hs, hef, hout⟩ := h
  have hold : ∀ s ∈ sigs (st.effDeps e), Rx.eff e ∈ st.ds.rx s := by
    intro s hs'
    simp only [sigs, List.mem_map] at hs'
    obtain ⟨d, hd, rfl⟩ := hs'
    exact (hef.conn e hde d hd).1
  obtain ⟨k2, w2, gd2, cp2, _, _, kf2, kc2⟩ :=
    linkEff_spec g hrm e (sigs (st.effDeps e)) [] st.ds hold
  generalize hds : linkEff g e (sigs (st.effDeps e)) [] st.ds = ds' at k2 w2 gd2 cp2 kf2 kc2
  have cv : curVer st.src ds' = curVer st.src st.ds := by
    funext s; cases s <;> simp [curVer, (k2 _).2.1]
  have cl : curVal st.src ds' = curVal st.src st.ds := by
    funext s; cases s <;> simp [curVal, (k2 _).1]
  have hok : ∀ x, OK st.src st.ds x → OK st.src ds' x := fun x h => OK.keep (fun y _ => k2 y) h
  have hdead : ∀ x, fset st.dead e true x = false → x ≠ e ∧ st.dead x = false := by
    intro x hx
    by_cases hxe : x = e
    · subst hxe; simp at hx
    · rw [fset_ne _ _ hxe] at hx; exact ⟨hxe, hx⟩
  have h2 : InvR g { st with ds := ds', dead := fset st.dead e true } R := by
    refine ⟨gd2 _ hg, cp2 hc, ?_, ?_, ?_⟩
    · intro x hx hl
      have hl' : st.live x = true := by
        simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hl ⊢
        exact ⟨(hdead x hl.1).2, hl.2⟩
      exact hs x hx hl'
    · refine ⟨fun f d hd => ?_, fun f d hd => ?_, fun f hdf d hd => ?_, fun x hx hdx hcl hX => ?_,
        fun f hdf hsf hran s hs' => ?_, fun f hdf hsf hran hw d hd => ?_,
        fun x hx hdx hst hX => hef.ran x hx (hdead x hdx).2 hst hX⟩
      · show d.ver ≤ ds'.wv; rw [w2]; exact hef.ver f d hd
      · show curVer st.src ds' d.sig = d.ver → curVal st.src ds' d.sig = d.val
        rw [cv, cl]; exact hef.ghost f d hd
      · obtain ⟨hfe, hdf'⟩ := hdead f hdf
        obtain ⟨a, b⟩ := hef.conn f hdf' d hd
        exact ⟨kf2 f _ hfe a, fun j hj => kc2 j f hfe (b j hj) (by rw [← hj]; exact a)⟩
      · obtain ⟨_, hdx'⟩ := hdead x hdx
        obtain ⟨a, b⟩ := hef.clean x hx hdx' hcl hX
        refine ⟨a, fun d hd => ?_⟩
        obtain ⟨c, o⟩ := b d hd
        exact ⟨by show curVer st.src ds' d.sig = d.ver; rw [cv]; exact c, fun j hj => hok j (o j hj)⟩
      · exact hef.trace f (hdead f hdf).2 hsf hran s hs'
      · exact hef.exact f (hdead f hdf).2 hsf hran hw d hd
    · intro x hx
      by_cases hxe : x = e
      · subst hxe; simp
      · simp only [fset_ne _ _ hxe]; exact hout x hx
  obtain ⟨a, b, c, d, f, e'⟩ := runTeardown_ok g true e _ h2
  unfold destroyTail
  rw [hds]
  refine ⟨a.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Recs.trans (st₂ := { st with ds := ds', dead := fset st.dead e true }) (Recs.refl st) b, c, f, d, ?_⟩
  show (runTeardown g true e _).ev ++ [.destroy e] = _
  rw [e']; rfl

/-- What a destruction keeps: the records of `Recs`, [[Destroyed]] below `e`, the destroyed
  effects, and the paused roots (sec-destroyeffect, sec-destroyeffectchildren). -/
def DFrame (e : Nat) (st st' : St V) : Prop :=
  Recs st st' ∧ (∀ x, x < e → st'.dead x = st.dead x) ∧
  (∀ x, st.dead x = true → st'.dead x = true) ∧ st'.paused = st.paused

theorem DFrame.refl (e : Nat) (st : St V) : DFrame e st st :=
  ⟨Recs.refl st, fun _ _ => rfl, fun _ h => h, rfl⟩

theorem DFrame.trans {e : Nat} {st₁ st₂ st₃ : St V} (h₁ : DFrame e st₁ st₂) (h₂ : DFrame e st₂ st₃) :
    DFrame e st₁ st₃ :=
  ⟨h₁.1.trans h₂.1, fun x hx => (h₂.2.1 x hx).trans (h₁.2.1 x hx),
   fun x h => h₂.2.2.1 x (h₁.2.2.1 x h), h₂.2.2.2.trans h₁.2.2.2⟩

theorem DFrame.mono_e {e e' : Nat} {st st' : St V} (h : DFrame e st st') (he : e' ≤ e) :
    DFrame e' st st' :=
  ⟨h.1, fun x hx => h.2.1 x (Nat.lt_of_lt_of_le hx he), h.2.2.1, h.2.2.2⟩

theorem runTd_dead : ∀ (p : Eff V) (st : St V), (runTd g p st).dead = st.dead
  | .done, _ => rfl
  | .read _ _, st => by simp only [runTd]; exact runTd_dead _ st
  | .readU _ _, st => by simp only [runTd]; exact runTd_dead _ st
  | .throw, _ => rfl
  | .write i v next, st => by
    simp only [runTd]; rw [runTd_dead next]; exact (set_life g st i v).1

theorem runTeardown_dead (d : Bool) (e : Nat) (st : St V) : (runTeardown g d e st).dead = st.dead := by
  unfold runTeardown; split
  · rfl
  · rw [runTd_dead]

/-- A destruction destroys and never creates. -/
theorem destroy_mono : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    ∀ x, st.dead x = true → (destroy g e st).dead x = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn x hx
  rw [destroy_eq]
  have hk : ((destroyKids g (fun c => decide (g.kind c ≠ .root)) e st)).dead x = true := by
    unfold destroyKids
    exact foldl_induct (I := fun (a : St V) => a.dead x = true) _ _ hx (by
      intro b c hc hb
      dsimp only
      split
      · have := ((mem_children g).mp hc)
        exact ih (g.nEff - c) (by omega) c b rfl x hb
      · exact hb)
  unfold destroyTail
  show (runTeardown g true e _).dead x = true
  rw [runTeardown_dead]
  show fset _ e true x = true
  by_cases hxe : x = e
  · subst hxe; simp
  · rw [fset_ne _ _ hxe]; exact hk

/-- Destroying the children of `e`, given what destroying each of them does. -/
theorem destroyKids_gen (P : Nat → Bool) (e : Nat) {R : List Nat}
    (hd : ∀ c ∈ children g e, ∀ st', InvR g st' R → st'.dead c = false →
      InvR g (destroy g c st') R ∧ DFrame c st' (destroy g c st') ∧ (destroy g c st').dead c = true)
    (st : St V) (h : InvR g st R) :
    InvR g (destroyKids g P e st) R ∧ DFrame (e + 1) st (destroyKids g P e st) ∧
    (∀ c ∈ children g e, P c = true → (destroyKids g P e st).dead c = true) := by
  unfold destroyKids
  have := foldl_facts (I := fun a => InvR g a R ∧ DFrame (e + 1) st a)
    (F := fun a c => P c = true → a.dead c = true)
    (f := fun a c => if a.dead c = false ∧ P c = true then destroy g c a else a)
    (fun b a a' _ hF hP => by
      split
      · exact destroy_mono g _ a b rfl a' (hF hP)
      · exact hF hP)
    (children g e) st ⟨h, DFrame.refl _ st⟩ ?_
  · exact ⟨this.1.1, this.1.2, this.2⟩
  · intro b c hc hI
    split
    · rename_i hcd
      obtain ⟨a1, a2, a3⟩ := hd c hc b hI.1 hcd.1
      have hec : e + 1 ≤ c := ((mem_children g).mp hc).2.1
      exact ⟨⟨a1, hI.2.trans (a2.mono_e hec)⟩, fun _ => a3⟩
    · rename_i hcd
      refine ⟨hI, fun hP => ?_⟩
      cases hb : b.dead c
      · exact absurd ⟨hb, hP⟩ hcd
      · rfl


theorem destroy_ok (hrm : g.Std) : ∀ (n e : Nat) (st : St V) (R : List Nat),
    g.nEff - e = n → InvR g st R → st.dead e = false →
    InvR g (destroy g e st) R ∧ DFrame e st (destroy g e st) ∧ (destroy g e st).dead e = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st R hn h hde
  rw [destroy_eq]
  obtain ⟨k1, k2, _⟩ := destroyKids_gen g (fun c => decide (g.kind c ≠ .root)) e
    (fun c hc st' h' hd' => by
      have := (mem_children g).mp hc
      exact ih (g.nEff - c) (by omega) c st' R rfl h' hd') st h
  have hde1 : (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st).dead e = false := by
    rw [k2.2.1 e (Nat.lt_succ_self e)]; exact hde
  obtain ⟨a, b, c, d, _, _⟩ := destroyTail_ok g hrm e _ k1 hde1
  refine ⟨a, ⟨k2.1.trans b, fun x hx => ?_, fun x hx => ?_, d.trans k2.2.2.2⟩, ?_⟩
  · rw [c, fset_ne _ _ (Nat.ne_of_lt hx)]; exact k2.2.1 x (Nat.lt_succ_of_lt hx)
  · rw [c]
    by_cases hxe : x = e
    · subst hxe; simp
    · rw [fset_ne _ _ hxe]; exact k2.2.2.1 x hx
  · rw [c]; simp

theorem destroyKids_ok (hrm : g.Std) (P : Nat → Bool) (e : Nat) {R : List Nat}
    (st : St V) (h : InvR g st R) :
    InvR g (destroyKids g P e st) R ∧ DFrame (e + 1) st (destroyKids g P e st) ∧
    (∀ c ∈ children g e, P c = true → (destroyKids g P e st).dead c = true) :=
  destroyKids_gen g P e (fun c _ st' h' hd' => destroy_ok g hrm _ c st' R rfl h' hd') st h

/-! ### Creating and running effects -/

theorem fresh_ok {R : List Nat} (c : Nat) (st : St V) (h : InvR g st R) (hc : c < g.nEff) :
    InvR g (fresh c st) (c :: R) := by
  obtain ⟨hg, hcn, hs, hef, hout⟩ := h
  refine ⟨hg, hcn, ?_, ?_, ?_⟩
  · intro x hx hl
    by_cases hxc : x = c
    · subst hxc; exact ⟨hc, Or.inr (List.mem_cons_self ..)⟩
    · have hx' : st.effStatus x ≠ .clean := by simpa [fresh, fset_ne _ _ hxc] using hx
      have hl' : st.live x = true := by simpa [St.live, fresh, fset_ne _ _ hxc] using hl
      obtain ⟨a, b⟩ := hs x hx' hl'
      exact ⟨a, b.imp id (List.mem_cons_of_mem _)⟩
  · refine ⟨fun f d hd => ?_, fun f d hd => ?_, fun f hdf d hd => ?_, fun x hx hdx hcl hX => ?_,
      fun f hdf hsf hran s hs' => ?_, fun f hdf hsf hran hw d hd => ?_, fun x hx hdx hst hX => ?_⟩
    rotate_left 6
    · by_cases hxc : x = c
      · subst hxc; simp [fresh] at hst
      · simp only [fresh, fset_ne _ _ hxc] at hdx hst ⊢
        exact hef.ran x hx hdx hst (fun hm => hX (by simp [fresh, List.mem_filter, hm, hxc]))
    · by_cases hfc : f = c
      · subst hfc; simp [fresh] at hd
      · simp only [fresh, fset_ne _ _ hfc] at hd; exact hef.ver f d hd
    · by_cases hfc : f = c
      · subst hfc; simp [fresh] at hd
      · simp only [fresh, fset_ne _ _ hfc] at hd; exact hef.ghost f d hd
    · by_cases hfc : f = c
      · subst hfc; simp [fresh] at hd
      · simp only [fresh, fset_ne _ _ hfc] at hd hdf; exact hef.conn f hdf d hd
    · by_cases hxc : x = c
      · subst hxc; simp [fresh] at hcl
      · simp only [fresh, fset_ne _ _ hxc] at hdx hcl ⊢
        exact hef.clean x hx hdx hcl (fun hm => hX (by simp [fresh, List.mem_filter, hm, hxc]))
    · by_cases hfc : f = c
      · subst hfc; simp [fresh] at hran
      · simp only [fresh, fset_ne _ _ hfc] at hdf hsf hran hs' ⊢
        exact hef.trace f hdf hsf hran s hs'
    · by_cases hfc : f = c
      · subst hfc; simp [fresh] at hran
      · simp only [fresh, fset_ne _ _ hfc] at hdf hsf hran hw hd ⊢
        exact hef.exact f hdf hsf hran hw d hd
  · intro x hx
    have : x ≠ c := by omega
    simp only [fresh, fset_ne _ _ this]; exact hout x hx

theorem fresh_user_ok {R : List Nat} (c : Nat) (st : St V) (h : InvR g st R) (hc : c < g.nEff) :
    InvR g { fresh c st with sched := (fresh c st).sched ++ [c] } R := by
  obtain ⟨a, b, s, d, e⟩ := fresh_ok g c st h hc
  refine ⟨a, b, fun x hx hl => ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, e⟩
  obtain ⟨p, q⟩ := s x hx hl
  refine ⟨p, ?_⟩
  rcases q with q | q
  · exact Or.inl (List.mem_append_left _ q)
  · rcases List.mem_cons.mp q with q | q
    · subst q; exact Or.inl (List.mem_append_right _ (List.mem_singleton_self _))
    · exact Or.inr q

theorem execEff_recs (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    (execEff g e p acc ws st).1.effDeps = st.effDeps ∧ (execEff g e p acc ws st).1.effRan = st.effRan
  | .done, _, _, _ => ⟨rfl, rfl⟩
  | .read s k, acc, ws, st => by simp only [execEff]; exact execEff_recs e _ _ _ _
  | .write i v next, acc, ws, st => by
    simp only [execEff]
    obtain ⟨a, b⟩ := execEff_recs e next acc _ (setBy g e st i v)
    exact ⟨a.trans (set_life g st i v).2.2.2.2.2.2.2.2, b.trans (set_effRan g st i v)⟩
  | .readU s k, acc, ws, st => by simp only [execEff]; exact execEff_recs e _ _ _ _
  | .throw, _, _, _ => ⟨rfl, rfl⟩

theorem selfInval_recs (e : Nat) : ∀ (ws : List Nat) (st : St V),
    (selfInval e ws st).effDeps = st.effDeps ∧ (selfInval e ws st).effRan = st.effRan
  | [], _ => ⟨rfl, rfl⟩
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).effDeps = _ ∧ (selfInval e ws (siStep e st i)).effRan = _
    rw [(selfInval_recs e ws _).1, (selfInval_recs e ws _).2]
    unfold siStep
    split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩

theorem runEff_frame (e : Nat) (st : St V) (x : Nat) (hx : x ≠ e) :
    (runEff g e st).effDeps x = st.effDeps x ∧ (runEff g e st).effRan x = st.effRan x := by
  unfold runEff
  generalize hr : execEff g e (g.eff e) [] [] (runStart e st) = r
  have h0 := execEff_recs g e (g.eff e) [] [] (runStart e st)
  rw [hr] at h0
  have hrc : ∀ st' : St V, (recheck e st').effDeps = st'.effDeps ∧ (recheck e st').effRan = st'.effRan := by
    intro st'; unfold recheck; split <;> exact ⟨rfl, rfl⟩
  have hsi : ∀ acc ws (st' : St V), (selfInvalIf e acc ws st').effDeps = st'.effDeps ∧
      (selfInvalIf e acc ws st').effRan = st'.effRan := by
    intro acc ws st'; unfold selfInvalIf; split
    · exact selfInval_recs e ws st'
    · exact ⟨rfl, rfl⟩
  dsimp only
  split
  · show (commitAbrupt g e r.2.1 r.1).effDeps x = _ ∧ (commitAbrupt g e r.2.1 r.1).effRan x = _
    simp only [commitAbrupt, fset_ne _ _ hx, h0.1, h0.2]
    exact ⟨rfl, rfl⟩
  show (recheck e _).effDeps x = _ ∧ (recheck e _).effRan x = _
  rw [(hrc _).1, (hrc _).2, (hsi _ _ _).1, (hsi _ _ _).2]
  simp only [commitEff, fset_ne _ _ hx, h0.1, h0.2]
  exact ⟨rfl, rfl⟩

theorem TraceAt.congr {st st' : St V} {e : Nat} (h : TraceAt g st e) (h1 : st'.effDeps e = st.effDeps e)
    (h2 : st'.effRan e = st.effRan e) (h3 : st'.dead e = false → st.dead e = false) : TraceAt g st' e := by
  unfold TraceAt at h ⊢; rw [h1, h2]; exact fun hd => h (h3 hd)

theorem runBody_ok (hgr : g.Acyclic) (hrm : g.Std) {R : List Nat} (e : Nat) (st : St V)
    (he : e < g.nEff) (h : InvR g st (e :: R)) (hde : st.dead e = false) :
    InvR g (runBody g e st) R ∧ TraceAt g (runBody g e st) e ∧
    (∀ x, x ≤ e → (runBody g e st).dead x = st.dead x ∧ (runBody g e st).inert x = st.inert x ∧
      (runBody g e st).susp x = st.susp x) ∧
    (∀ x, x < e → (runBody g e st).effDeps x = st.effDeps x ∧
      (runBody g e st).effRan x = st.effRan x) := by
  obtain ⟨k1, k2, _⟩ := destroyKids_ok g hrm (destroyable g e) e st h
  generalize hs1 : destroyKids g (destroyable g e) e st = st1 at k1 k2
  obtain ⟨t1, t2, t3, _, _, _⟩ := runTeardown_ok g false e st1 k1
  generalize hs2 : runTeardown g false e st1 = st2 at t1 t2 t3
  have hde2 : st2.dead e = false := by rw [t3, k2.2.1 e (Nat.lt_succ_self e)]; exact hde
  obtain ⟨r1, r2, r3, r4, _, _, r7⟩ := runEff_ok g hgr hrm e he R st2 hde2 t1.1 t1.2.1 t1.2.2.1 t1.2.2.2.1
  have rl := runEff_life g e st2
  have r5 : ∀ x, g.nEff ≤ x → (runEff g e st2).dead x = true := by
    intro x hx; rw [St.life_dead rl]; exact t1.2.2.2.2 x hx
  have hi : InvR g (runEff g e st2) R := ⟨r1, r2, r3, r4, r5⟩
  unfold runBody
  dsimp only
  rw [hs1, hs2]
  refine ⟨hi.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, r7.congr g rfl rfl id, ?_, ?_⟩
  · intro x hx
    show (runEff g e st2).dead x = st.dead x ∧ (runEff g e st2).inert x = st.inert x ∧
      (runEff g e st2).susp x = st.susp x
    rw [St.life_dead rl, St.life_inert rl, St.life_susp rl, t3, t2.1, t2.2.1]
    exact ⟨k2.2.1 x (Nat.lt_succ_of_le hx), by rw [k2.1.1], by rw [k2.1.2.1]⟩
  · intro x hx
    show (runEff g e st2).effDeps x = st.effDeps x ∧ (runEff g e st2).effRan x = st.effRan x
    obtain ⟨a, b⟩ := runEff_frame g e st2 x (Nat.ne_of_lt hx)
    rw [a, b, t2.2.2.1, t2.2.2.2.1, k2.1.2.2.1, k2.1.2.2.2.1]
    exact ⟨rfl, rfl⟩


/-- The boundary search of InvokeErrorBoundary keeps the invariants; it only destroys effects. -/
theorem boundaryUp_ok (hrm : g.Std) {R : List Nat} : ∀ (a : Nat) (st : St V), InvR g st R →
    InvR g (boundaryUp g a st) R ∧ Recs st (boundaryUp g a st) ∧
    (∀ x, st.dead x = true → (boundaryUp g a st).dead x = true) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st h
  unfold boundaryUp
  split
  · split
    · obtain ⟨k1, k2, _⟩ := destroyKids_ok g hrm (fun c => decide (g.kind c ≠ .root)) a
        { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) }
        (h.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact ⟨k1, k2.1, k2.2.2.1⟩
    · exact ⟨h, Recs.refl st, fun _ h => h⟩
  · split
    · exact ⟨h, Recs.refl st, fun _ h => h⟩
    · split
      · split
        · exact ⟨h, Recs.refl st, fun _ h => h⟩
        · exact ih _ (by assumption) st h
      · exact ⟨h, Recs.refl st, fun _ h => h⟩

/-- InvokeErrorBoundary (sec-invokeerrorboundary) keeps the invariants. -/
theorem invokeBoundary_ok (hrm : g.Std) {R : List Nat} (a : Nat) (st : St V) (h : InvR g st R) :
    InvR g (invokeBoundary g a st) R ∧ Recs st (invokeBoundary g a st) ∧
    (∀ x, st.dead x = true → (invokeBoundary g a st).dead x = true) := by
  unfold invokeBoundary
  split
  · exact ⟨h.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Recs.refl st, fun _ h => h⟩
  · exact boundaryUp_ok g hrm a st h

/-- HandleError (sec-handleerror) keeps the invariants; it only destroys effects. -/
theorem handleError_ok (hrm : g.Std) {R : List Nat} (e : Nat) (st : St V) (h : InvR g st R)
    (hde : st.dead e = false) :
    InvR g (handleError g e st) R ∧ Recs st (handleError g e st) ∧
    (∀ x, st.dead x = true → (handleError g e st).dead x = true) := by
  unfold handleError
  split
  · obtain ⟨d1, d2, _⟩ := destroy_ok g hrm _ e { st with exc := false } R rfl
      (h.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hde
    dsimp only
    split
    · exact ⟨d1.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, d2.1, d2.2.2.1⟩
    · rename_i p _
      obtain ⟨b1, b2, b3⟩ := invokeBoundary_ok g hrm (R := R) p
        { destroy g e { st with exc := false } with exc := true }
        (d1.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact ⟨b1, d2.1.trans b2, fun x hx => b3 x (d2.2.2.1 x hx)⟩
  · exact invokeBoundary_ok g hrm e st h

/-- **RunEffect keeps the invariants** (sec-runeffect, sec-createeffect): destroying the
  children, the teardown, the run, HandleError if it threw, and the runs of the children it
  creates. -/
theorem runEffect_ok (hgr : g.Acyclic) (hrm : g.Std) : ∀ (n e : Nat) (st : St V)
    (R : List Nat), g.nEff - e = n → e < g.nEff → InvR g st (e :: R) →
    InvR g (runEffect g e st) R ∧
    (∀ x, x ≤ e → ((runEffect g e st).dead x = false → st.dead x = false) ∧
      (runEffect g e st).inert x = st.inert x ∧ (runEffect g e st).susp x = st.susp x) ∧
    (∀ x, x < e → (runEffect g e st).effDeps x = st.effDeps x ∧
      (runEffect g e st).effRan x = st.effRan x) ∧
    TraceAt g (runEffect g e st) e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st R hn he h
  rw [runEffect_eq]
  split
  · rename_i hd
    refine ⟨h.pop g (Or.inl (by simp [St.live, hd])), fun _ _ => ⟨id, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun h' => by rw [hd] at h'; cases h'⟩
  · rename_i hd
    have hde : st.dead e = false := by simpa using hd
    obtain ⟨b1, b2, b3, b4⟩ := runBody_ok g hgr hrm e st he h hde
    generalize runBody g e st = st1 at b1 b2 b3 b4
    have hm : ∀ {s s' : St V} (x : Nat), (∀ x, s.dead x = true → s'.dead x = true) →
        s'.dead x = false → s.dead x = false := by
      intro s s' x hmono hd'
      cases hq : s.dead x
      · rfl
      · rw [hmono x hq] at hd'; cases hd'
    split
    · obtain ⟨c1, c2, c3⟩ := handleError_ok g hrm e st1 b1 (by rw [(b3 e (Nat.le_refl e)).1]; exact hde)
      refine ⟨c1, fun x hx => ⟨fun hd' => ?_, ?_, ?_⟩, fun x hx => ?_, ?_⟩
      · rw [← (b3 x hx).1]; exact hm x c3 hd'
      · rw [c2.1]; exact (b3 x hx).2.1
      · rw [c2.2.1]; exact (b3 x hx).2.2
      · rw [c2.2.2.1, c2.2.2.2.1]; exact b4 x hx
      · exact b2.congr g (by rw [c2.2.2.1]) (by rw [c2.2.2.2.1]) (hm e c3)
    have := foldl_induct (I := fun (a : St V) => InvR g a R ∧
        (∀ x, x ≤ e → (a.dead x = false → st1.dead x = false) ∧ a.inert x = st1.inert x ∧
          a.susp x = st1.susp x) ∧
        (∀ x, x ≤ e → a.effDeps x = st1.effDeps x ∧ a.effRan x = st1.effRan x))
      (f := fun a c => if a.exc = false ∧ a.dead e = false then createStep g (runEffect g c) c a else a)
      (children g e) st1
      ⟨b1, fun _ _ => ⟨id, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩ (by
        intro a c hc ha
        obtain ⟨hcn, hec, _⟩ := (mem_children g).mp hc
        obtain ⟨a1, a2, a3⟩ := ha
        split
        · unfold createStep
          split
          · split
            · refine ⟨fresh_user_ok g c a a1 hcn, fun x hx => ?_, fun x hx => ?_⟩
              · have hxc : x ≠ c := by omega
                simp only [fresh, fset_ne _ _ hxc]; exact a2 x hx
              · have hxc : x ≠ c := by omega
                simp only [fresh, fset_ne _ _ hxc]; exact a3 x hx
            · obtain ⟨q1, q2, q3, _⟩ := ih (g.nEff - c) (by omega) c (fresh c a) R rfl hcn
                (fresh_ok g c a a1 hcn)
              refine ⟨q1, fun x hx => ?_, fun x hx => ?_⟩
              · have hxc : x ≠ c := by omega
                obtain ⟨u1, u2, u3⟩ := q2 x (by omega)
                rw [u2, u3]
                simp only [fresh, fset_ne _ _ hxc] at u1 ⊢
                exact ⟨fun h' => (a2 x hx).1 (u1 h'), (a2 x hx).2⟩
              · have hxc : x ≠ c := by omega
                obtain ⟨u1, u2⟩ := q3 x (by omega)
                rw [u1, u2]
                simp only [fresh, fset_ne _ _ hxc]; exact a3 x hx
          · exact ⟨a1, a2, a3⟩
        · exact ⟨a1, a2, a3⟩)
    obtain ⟨f1, f2, f3⟩ := this
    refine ⟨f1, fun x hx => ⟨fun h' => ?_, ?_, ?_⟩, fun x hx => ?_, ?_⟩
    · rw [← (b3 x hx).1]; exact (f2 x hx).1 h'
    · rw [(f2 x hx).2.1]; exact (b3 x hx).2.1
    · rw [(f2 x hx).2.2]; exact (b3 x hx).2.2
    · rw [(f3 x (Nat.le_of_lt hx)).1, (f3 x (Nat.le_of_lt hx)).2]; exact b4 x hx
    · exact b2.congr g (f3 e (Nat.le_refl e)).1 (f3 e (Nat.le_refl e)).2 (f2 e (Nat.le_refl e)).1

theorem isDirtyEff_life (st : St V) (e : Nat) : (isDirtyEff g st e).2.life = st.life := by
  unfold isDirtyEff
  split
  · rfl
  · rfl
  · dsimp only
    split <;> rfl

/-- The effects that the schedule must account for besides the scheduled ones: `R`, or, while an
  exception propagates (`exc`), all effects, since the traversal and RunUserEffects have ended
  abruptly and the flush drops the batch (step 3.b of sec-flushbatch). -/
def excR (st : St V) (R : List Nat) : List Nat := if st.exc = true then List.range g.nEff else R

theorem InvR.all {st : St V} {R : List Nat} (h : InvR g st R) : InvR g st (List.range g.nEff) :=
  ⟨h.1, h.2.1, fun x hx hl => ⟨(h.2.2.1 x hx hl).1, Or.inr (List.mem_range.mpr (h.2.2.1 x hx hl).1)⟩,
   h.2.2.2⟩

theorem InvR.toExc {st : St V} {R : List Nat} (h : InvR g st R) : InvR g st (excR g st R) := by
  unfold excR; split
  · exact h.all g
  · exact h

theorem InvR.excMono {st : St V} {R R' : List Nat} (h : InvR g st (excR g st R))
    (hR : ∀ x ∈ R, x ∈ R') : InvR g st (excR g st R') := by
  unfold excR at h ⊢
  split
  · rename_i hx; rw [ite_eq_left hx] at h; exact h
  · rename_i hx; rw [ite_eq_right hx] at h; exact h.mono g hR

/-- Visiting an effect keeps the invariants. -/
theorem visit_ok (hgr : g.Acyclic) (hrm : g.Std) (e : Nat) (he : e < g.nEff)
    (R : List Nat) (st : St V) (h : InvR g st (excR g st (e :: R))) :
    InvR g (visit g st e) (excR g (visit g st e) R) := by
  by_cases hx : st.exc = true
  · have hv : visit g st e = st := by unfold visit; rw [ite_eq_left hx]
    rw [hv]; unfold excR at h ⊢; rw [ite_eq_left hx] at h; rw [ite_eq_left hx]; exact h
  apply InvR.toExc g
  unfold excR at h; rw [ite_eq_right hx] at h
  unfold visit; rw [ite_eq_right hx]
  split
  · rename_i hl
    obtain ⟨hg, hc, hs, hef, hout⟩ := h
    obtain ⟨p1, p2, p3, p4, p5, _, p7, p8, p9⟩ := isDirtyEff_ok g hgr hrm st e hg hc hef
    have hlf := isDirtyEff_life g st e
    have hs1 : SchedInvR g (isDirtyEff g st e).2 (e :: R) := by
      intro x hx hlx
      have hlx' : st.live x = true := by rw [← St.life_live hlf]; exact hlx
      by_cases hxe : x = e
      · subst hxe
        cases hb : (isDirtyEff g st x).1
        · rw [p8 hb] at hx; exact absurd rfl hx
        · have := hs x (p9 hb).2 hlx'
          exact ⟨this.1, by rw [p5]; exact this.2⟩
      · rw [p7 x hxe] at hx
        have := hs x hx hlx'
        exact ⟨this.1, by rw [p5]; exact this.2⟩
    have hi : InvR g (isDirtyEff g st e).2 (e :: R) :=
      ⟨by rw [p1]; exact p2, p3, hs1, p4, fun x hx => by rw [St.life_dead hlf]; exact hout x hx⟩
    generalize isDirtyEff g st e = r at p1 p2 p3 p4 p5 p7 p8 p9 hs1 hi hlf
    obtain ⟨b, st'⟩ := r
    simp only at p8 hi ⊢
    cases b with
    | false => exact hi.pop g (Or.inr (p8 rfl))
    | true => exact (runEffect_ok g hgr hrm _ e st' R rfl he hi).1
  · rename_i hl
    exact h.pop g (Or.inl (by simpa using hl))

theorem foldl_visit_ok (hgr : g.Acyclic) (hrm : g.Std) (R : List Nat) :
    ∀ (l : List Nat) (st : St V), (∀ e ∈ l, e < g.nEff) → InvR g st (excR g st (l ++ R)) →
    InvR g (l.foldl (visit g) st) (excR g (l.foldl (visit g) st) R)
  | [], st, _, h => h
  | e :: l, st, hl, h => by
    simp only [List.foldl_cons]
    exact foldl_visit_ok hgr hrm R l _ (fun x hx => hl x (by simp [hx]))
      (visit_ok g hgr hrm e (hl e (by simp)) _ st h)

theorem mem_trav_user {x : Nat} (hx : x < g.nEff) : x ∈ travList g ++ userList g := by
  by_cases hk : g.kind x = .user
  · exact List.mem_append_right _ (by simp [userList, List.mem_filter, hx, hk])
  · exact List.mem_append_left _ (by simp [travList, List.mem_filter, hx, hk])

theorem InvR.userRun {st : St V} (h : InvR g st (userList g)) : InvR g st (userRun g st) := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, fun x hx hl => ?_, d, e⟩
  have := c x hx hl
  refine ⟨this.1, this.2.imp id (fun hm => ?_)⟩
  exact List.mem_filter.mpr ⟨hm, by simp [hl, hx]⟩

theorem mem_userRun {st : St V} {e : Nat} (h : e ∈ userRun g st) : e < g.nEff := by
  exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp h).1).1

/-- **A traversal keeps the invariants** (step 5 of sec-processbatch). The traversal visits every
  effect that is not a user effect, so the effects `H` that may be missing from the schedule before
  it are visited too; afterwards, only the user effects may be missing. -/
theorem pass_ok (hgr : g.Acyclic) (hrm : g.Std) {H : List Nat} (st : St V)
    (h : InvR g st H) : InvR g (pass g st) (excR g (pass g st) (userList g)) := by
  have h0 : InvR g { st with sched := [], again := false }
      (excR g { st with sched := [], again := false } (travList g ++ userList g)) := by
    obtain ⟨a, b, c, d, e⟩ := h
    refine InvR.toExc g ⟨a, b, fun x hx hl => ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, e⟩
    have := c x hx hl
    exact ⟨this.1, Or.inr (mem_trav_user g this.1)⟩
  exact foldl_visit_ok g hgr hrm (userList g) (travList g) _
    (fun e he => by simp [travList, List.mem_filter] at he; exact he.1) h0

/-- **The end of a batch keeps the invariants** (steps 6 to 12 of sec-processbatch). -/
theorem commit_ok (hgr : g.Acyclic) (hrm : g.Std) (st : St V)
    (h : InvR g st (userList g)) : InvR g (commit g st) (excR g (commit g st) []) := by
  have h1' : InvR g { st with prev := fun _ => none }
      (excR g { st with prev := fun _ => none } (userRun g st ++ [])) := by
    rw [List.append_nil]
    exact InvR.toExc g (h.userRun.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have h2 := foldl_visit_ok g hgr hrm [] _ _ (fun e he => mem_userRun g he) h1'
  exact h2.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The invariant of the states that a flush goes through: `Inv`, except for the effects `held`
  that an earlier flush dropped, and, between two traversals of a batch, the user effects; while
  an exception propagates, the schedule is not constrained (the flush drops the batch). -/
def InvF (st : St V) : Prop :=
  InvR g st (excR g st (st.held ++ if st.mid = true then userList g else []))

/-- **One step of a flush keeps the invariants.** -/
theorem step_ok (hgr : g.Acyclic) (hrm : g.Std) (st : St V) (h : InvF g st) : InvF g (step g st) := by
  have h1 := pass_ok g hgr hrm st h
  unfold step
  dsimp only
  split
  · rename_i hx
    unfold InvF excR; rw [ite_eq_left hx]
    unfold excR at h1; rw [ite_eq_left hx] at h1; exact h1
  · rename_i hx
    unfold excR at h1; rw [ite_eq_right hx] at h1
    split
    · unfold InvF
      apply InvR.toExc g
      show InvR g { pass g st with mid := true } ((pass g st).held ++ if true = true then userList g else [])
      simp only [ite_true]
      exact InvR.mono g (InvR.of_eq (st' := { pass g st with mid := true }) g h1
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun x hx => List.mem_append_right _ hx)
    · have h2 := commit_ok g hgr hrm _ h1
      unfold InvF
      exact h2.excMono g (fun x hx => by simp at hx)

theorem flushLoop_ok_props (P : St V → Prop) (hstep : ∀ st, P st → P (step g st)) :
    ∀ (n : Nat) (st st' : St V), P st → st.exc = false → flushLoop g n st = .ok st' →
      P st' ∧ st'.sched = [] ∧ st'.mid = false ∧ st'.exc = false
  | 0, st, st', h0, hx, hf => by
    unfold flushLoop at hf
    split at hf
    · rename_i h; cases hf; exact ⟨h0, h.1, h.2, hx⟩
    · cases hf
  | n + 1, st, st', h0, hx, hf => by
    unfold flushLoop at hf
    split at hf
    · rename_i h; cases hf; exact ⟨h0, h.1, h.2, hx⟩
    · dsimp only at hf
      split at hf
      · cases hf
      · rename_i hx1
        exact flushLoop_ok_props P hstep n _ st' (hstep _ h0) (by simpa using hx1) hf

theorem flushLoop_depth_props (P : St V → Prop) (hstep : ∀ st, P st → P (step g st)) :
    ∀ (n : Nat) (st st' : St V), P st → flushLoop g n st = .depthExceeded st' → P st'
  | 0, st, st', h0, hf => by
    unfold flushLoop at hf
    split at hf
    · cases hf
    · cases hf; exact h0
  | n + 1, st, st', h0, hf => by
    unfold flushLoop at hf
    split at hf
    · cases hf
    · dsimp only at hf
      split at hf
      · cases hf
      · exact flushLoop_depth_props P hstep n _ st' (hstep _ h0) hf

theorem flushLoop_error_props (P : St V → Prop) (hstep : ∀ st, P st → P (step g st)) :
    ∀ (n : Nat) (st st' : St V), P st → flushLoop g n st = .error st' → P st'
  | 0, st, st', _, hf => by
    unfold flushLoop at hf
    split at hf <;> cases hf
  | n + 1, st, st', h0, hf => by
    unfold flushLoop at hf
    split at hf
    · cases hf
    · dsimp only at hf
      split at hf
      · cases hf; exact hstep _ h0
      · exact flushLoop_error_props P hstep n _ st' (hstep _ h0) hf

/-- A property of the states that a flush goes through, which does not depend on the teardown
  view (`flushing`, `tview`) and on the [[Previous]] of the current batch (`prev`), holds at its
  end. -/
theorem flush_ok_props (P : St V → Prop) (hstep : ∀ st, P st → P (step g st))
    (hview : ∀ st (b : Bool) (t p : Nat → Option (V × Nat)),
      P st → P { st with flushing := b, tview := t, prev := p })
    (n : Nat) (st st' : St V)
    (h1 : P { st with flushing := true, tview := st.prev, mid := false, exc := false })
    (hf : flush g n st = .ok st') :
    P st' ∧ st'.sched = [] ∧ st'.mid = false ∧ st'.exc = false := by
  unfold flush at hf
  generalize hl : flushLoop g n { st with flushing := true, tview := st.prev, mid := false, exc := false } = o at hf
  cases o with
  | ok s =>
    cases hf
    obtain ⟨a, b, c, d⟩ := flushLoop_ok_props g P hstep n _ s h1 rfl hl
    exact ⟨hview s false s.tview (fun _ => none) a, b, c, d⟩
  | depthExceeded s => cases hf
  | error s => cases hf

/-- A property of the states that a flush goes through, which does not depend on the teardown
  view and is kept when the batch is dropped (step 3.b of sec-flushbatch), holds at the end of a
  flush stopped by the round limit. -/
theorem flush_depth_props (P : St V → Prop) (hstep : ∀ st, P st → P (step g st))
    (Q : St V → Prop)
    (hdrop : ∀ st, P st → Q { st with mid := false, sched := [], held := st.held ++ pending g st })
    (hview' : ∀ st (b : Bool) (t p : Nat → Option (V × Nat)),
      Q st → Q { st with flushing := b, tview := t, prev := p })
    (n : Nat) (st st' : St V)
    (h1 : P { st with flushing := true, tview := st.prev, mid := false, exc := false })
    (hf : flush g n st = .depthExceeded st') : Q st' := by
  unfold flush at hf
  generalize hl : flushLoop g n { st with flushing := true, tview := st.prev, mid := false, exc := false } = o at hf
  cases o with
  | ok s => cases hf
  | depthExceeded s =>
    cases hf
    exact hview' _ false s.tview (fun _ => none) (hdrop _ (flushLoop_depth_props g P hstep n _ s h1 hl))
  | error s => cases hf

/-- The same for a flush that ends with an exception that no error boundary handles
  (reactivity.error.effect-no-boundary-ends-flush). -/
theorem flush_error_props (P : St V → Prop) (hstep : ∀ st, P st → P (step g st))
    (Q : St V → Prop)
    (hdrop : ∀ st, P st →
      Q { st with mid := false, sched := [], held := st.held ++ pending g st, exc := false })
    (hview' : ∀ st (b : Bool) (t p : Nat → Option (V × Nat)),
      Q st → Q { st with flushing := b, tview := t, prev := p })
    (n : Nat) (st st' : St V)
    (h1 : P { st with flushing := true, tview := st.prev, mid := false, exc := false })
    (hf : flush g n st = .error st') : Q st' := by
  unfold flush at hf
  generalize hl : flushLoop g n { st with flushing := true, tview := st.prev, mid := false, exc := false } = o at hf
  cases o with
  | ok s => cases hf
  | depthExceeded s => cases hf
  | error s =>
    cases hf
    exact hview' _ false s.tview (fun _ => none) (hdrop _ (flushLoop_error_props g P hstep n _ s h1 hl))

theorem InvR.view {st : St V} {R : List Nat} (h : InvR g st R) (b : Bool)
    (t p : Nat → Option (V × Nat)) : InvR g { st with flushing := b, tview := t, prev := p } R :=
  InvR.of_eq g h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Inv.view {st : St V} (h : Inv g st) (b : Bool) (t p : Nat → Option (V × Nat)) :
    Inv g { st with flushing := b, tview := t, prev := p } :=
  InvR.view g h b t p

theorem InvF.view {st : St V} (h : InvF g st) (b : Bool) (t p : Nat → Option (V × Nat)) :
    InvF g { st with flushing := b, tview := t, prev := p } :=
  InvR.view g h b t p

/-- Dropping the batch (step 3.b of sec-flushbatch): the effects that were scheduled, or that the
  batch was to run, are no longer scheduled, and `held` lists them. -/
theorem InvR.drop {st : St V} {R : List Nat} (h : InvR g st R) :
    InvR g { st with mid := false, sched := [], held := st.held ++ pending g st }
      (st.held ++ pending g st) := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, fun x hx hl => ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, e⟩
  obtain ⟨p, _⟩ := c x hx hl
  refine ⟨p, Or.inr (List.mem_append_right _ ?_)⟩
  have hl' : st.live x = true := hl
  have hx' : st.effStatus x ≠ .clean := hx
  exact List.mem_filter.mpr ⟨List.mem_range.mpr p, by simp [hl', hx']⟩

theorem InvR.dropE {st : St V} {R : List Nat} (h : InvR g st R) :
    InvR g { st with mid := false, sched := [], held := st.held ++ pending g st, exc := false }
      (st.held ++ pending g st) :=
  (h.drop g).of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ### Pausing and resuming -/

theorem InvR.inert_up {st : St V} {R : List Nat} (h : InvR g st R) (I : Nat → Bool)
    (hI : ∀ x, st.inert x = true → I x = true) : InvR g { st with inert := I } R := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, fun x hx hl => c x hx ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, e⟩
  simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hl ⊢
  refine ⟨hl.1, ?_⟩
  cases hx' : st.inert x
  · rfl
  · have := hI x hx'; rw [hl.2] at this; cases this

theorem pauseRec_shape : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    ∃ I : Nat → Bool, pauseRec g e st = { st with inert := I } ∧ ∀ x, st.inert x = true → I x = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [pauseRec_eq]
  exact foldl_induct (I := fun (a : St V) => ∃ I : Nat → Bool, a = { st with inert := I } ∧
      ∀ x, st.inert x = true → I x = true) _ _
    ⟨fset st.inert e true, rfl, fun x hx => by
      by_cases hxe : x = e
      · subst hxe; simp
      · rw [fset_ne _ _ hxe]; exact hx⟩ (by
      intro a c hc ⟨I, ha, hI⟩
      split
      · exact ⟨I, ha, hI⟩
      · have := (mem_children g).mp hc
        obtain ⟨I', h1, h2⟩ := ih (g.nEff - c) (by omega) c a rfl
        refine ⟨I', by rw [h1, ha], fun x hx => h2 x (by rw [ha]; exact hI x hx)⟩)

theorem pause_ok {R : List Nat} (e : Nat) (st : St V) (h : InvR g st R) : InvR g (pause g e st) R := by
  unfold pause
  split
  · exact h
  · obtain ⟨I, h1, h2⟩ := pauseRec_shape g _ e { st with paused := fset st.paused e true } rfl
    rw [h1]
    have h' : InvR g { st with paused := fset st.paused e true } R :=
      h.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact h'.inert_up g I h2

theorem effGood_scheduleEffect {st : St V} {X : Nat → Prop} (h : EffGoodX g st X) (e : Nat) {s : Status}
    (hs : s ≠ .clean) : EffGoodX g (scheduleEffect st e s) X := by
  refine ⟨h.ver, h.ghost, h.conn, fun x hx hdx hcl hX => ?_, h.trace, h.exact, fun x hx hdx hst hX => ?_⟩
  rotate_left 1
  · refine h.ran x hx hdx (fun hd => hst ?_) hX
    by_cases hxe : x = e
    · subst hxe; simp [scheduleEffect, hd]
    · simp [scheduleEffect, fset_ne _ _ hxe, hd]
  by_cases hxe : x = e
  · subst hxe; exact absurd hcl (scheduleEffect_not_clean st x hs)
  · have : st.effStatus x = .clean := by simpa [scheduleEffect, fset_ne _ _ hxe] using hcl
    exact h.clean x hx hdx this hX

theorem resumeRec_ok {R : List Nat} (top : Nat) : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    InvR g st R → InvR g (resumeRec g top e st) R := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [resumeRec_eq]
  split
  · exact h
  · have h1 : InvR g (if st.inert e = true then
          (if (({ st with inert := fset st.inert e false } : St V).effStatus e ≠ .clean ∧
              ({ st with inert := fset st.inert e false } : St V).dead e = false ∧ e < g.nEff) then
            scheduleEffect { st with inert := fset st.inert e false } e .maybeDirty
          else { st with inert := fset st.inert e false })
         else st) R := by
      obtain ⟨a, b, c, d, f⟩ := h
      split
      · split
        · rename_i _ hcond
          refine ⟨a, b, fun x hx hl => ?_, effGood_scheduleEffect g
            (d.of_eq' (st' := { st with inert := fset st.inert e false }) g rfl rfl rfl rfl rfl rfl rfl)
            e (s := .maybeDirty) (by simp), f⟩
          by_cases hxe : x = e
          · subst hxe; exact ⟨hcond.2.2, Or.inl (by simp [scheduleEffect])⟩
          · have hx' : st.effStatus x ≠ .clean := by simpa [scheduleEffect, fset_ne _ _ hxe] using hx
            have hl' : st.live x = true := by
              simpa [St.live, scheduleEffect, fset_ne _ _ hxe] using hl
            obtain ⟨p, q⟩ := c x hx' hl'
            exact ⟨p, q.imp (fun m => by simp [scheduleEffect, m]) id⟩
        · rename_i _ hcond
          refine ⟨a, b, fun x hx hl => ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, f⟩
          by_cases hxe : x = e
          · subst hxe
            exfalso
            have hdx : st.dead x = false := by
              simp [St.live] at hl; first | exact hl | exact hl.1
            apply hcond
            refine ⟨hx, hdx, ?_⟩
            rcases Nat.lt_or_ge x g.nEff with hlt | hge
            · exact hlt
            · have := f x hge
              rw [hdx] at this; cases this
          · have hl' : st.live x = true := by simpa [St.live, fset_ne _ _ hxe] using hl
            exact c x hx hl'
      · exact ⟨a, b, c, d, f⟩
    exact foldl_induct (I := fun (a : St V) => InvR g a R) _ _ h1 (by
      intro a c hc ha
      have := (mem_children g).mp hc
      exact ih (g.nEff - c) (by omega) c a rfl ha)

theorem resume_ok {R : List Nat} (e : Nat) (st : St V) (h : InvR g st R) : InvR g (resume g e st) R :=
  resumeRec_ok g e _ e _ rfl (h.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-! ### Owned effects -/

/-- Steps 1.d and 1.e of SuspendOwnedEffects: the effect leaves the [[Reactions]] of its
  dependencies, which are emptied, and is marked as suspended. -/
theorem detach_ok (hrm : g.Std) {R : List Nat} (e : Nat) (st : St V) (h : InvR g st R)
    (hde : st.dead e = false) :
    InvR g { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds,
                     effDeps := fset st.effDeps e [], susp := fset st.susp e true } R := by
  obtain ⟨hg, hc, hs, hef, hout⟩ := h
  have hold : ∀ s ∈ sigs (st.effDeps e), Rx.eff e ∈ st.ds.rx s := by
    intro s hs'
    simp only [sigs, List.mem_map] at hs'
    obtain ⟨d, hd, rfl⟩ := hs'
    exact (hef.conn e hde d hd).1
  obtain ⟨k2, w2, gd2, cp2, _, _, kf2, kc2⟩ :=
    linkEff_spec g hrm e (sigs (st.effDeps e)) [] st.ds hold
  generalize linkEff g e (sigs (st.effDeps e)) [] st.ds = ds' at k2 w2 gd2 cp2 kf2 kc2
  have cv : curVer st.src ds' = curVer st.src st.ds := by
    funext s; cases s <;> simp [curVer, (k2 _).2.1]
  have cl : curVal st.src ds' = curVal st.src st.ds := by
    funext s; cases s <;> simp [curVal, (k2 _).1]
  have hok : ∀ x, OK st.src st.ds x → OK st.src ds' x := fun x h => OK.keep (fun y _ => k2 y) h
  refine ⟨gd2 _ hg, cp2 hc, fun x hx hl => hs x hx hl, ?_, hout⟩
  refine ⟨fun f d hd => ?_, fun f d hd => ?_, fun f hdf d hd => ?_, fun x hx hdx hcl hX => ?_,
    fun f hdf hsf hran s hs' => ?_, fun f hdf hsf hran hw d hd => ?_, hef.ran⟩
  · by_cases hfe : f = e
    · subst hfe; simp at hd
    · simp only [fset_ne _ _ hfe] at hd
      show d.ver ≤ ds'.wv; rw [w2]; exact hef.ver f d hd
  · by_cases hfe : f = e
    · subst hfe; simp at hd
    · simp only [fset_ne _ _ hfe] at hd
      show curVer st.src ds' d.sig = d.ver → curVal st.src ds' d.sig = d.val
      rw [cv, cl]; exact hef.ghost f d hd
  · by_cases hfe : f = e
    · subst hfe; simp at hd
    · simp only [fset_ne _ _ hfe] at hd
      obtain ⟨a, b⟩ := hef.conn f hdf d hd
      exact ⟨kf2 f _ hfe a, fun j hj => kc2 j f hfe (b j hj) (by rw [← hj]; exact a)⟩
  · by_cases hxe : x = e
    · subst hxe
      refine ⟨(hef.clean x hx hdx hcl hX).1, fun d hd => ?_⟩
      simp at hd
    · obtain ⟨a, b⟩ := hef.clean x hx hdx hcl hX
      refine ⟨a, fun d hd => ?_⟩
      simp only [fset_ne _ _ hxe] at hd
      obtain ⟨c, o⟩ := b d hd
      exact ⟨by show curVer st.src ds' d.sig = d.ver; rw [cv]; exact c, fun j hj => hok j (o j hj)⟩
  · by_cases hfe : f = e
    · subst hfe; simp at hsf
    · simp only [fset_ne _ _ hfe] at hsf hs' ⊢; exact hef.trace f hdf hsf hran s hs'
  · by_cases hfe : f = e
    · subst hfe; simp at hsf
    · simp only [fset_ne _ _ hfe] at hsf hw hd ⊢; exact hef.exact f hdf hsf hran hw d hd

theorem suspend_ok (hrm : g.Std) {R : List Nat} (e : Nat) (st : St V) (h : InvR g st R) :
    InvR g (suspend g e st) R := by
  unfold suspend
  split
  · exact h
  · rename_i hd
    have hde : st.dead e = false := by simpa using hd
    split
    · exact h
    · rename_i p _
      have h0 : InvR g { st with td := fset st.td e none, ev := st.ev ++ [.suspend e] } R :=
        h.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨a, b, c, _, _, _⟩ := runTd_ok g p _ h0
      generalize runTd g p { st with td := fset st.td e none, ev := st.ev ++ [.suspend e] } = st1 at a b c
      have hde1 : st1.dead e = false := by rw [c]; exact hde
      have h2 := detach_ok g hrm e st1 a hde1
      dsimp only
      simp only [hrm.1]
      have h3 : InvR g ({ st1 with
          ds := linkEff g e (sigs (st1.effDeps e)) [] st1.ds
          effDeps := fset st1.effDeps e []
          susp := fset st1.susp e true
          kidsGen := fset st1.kidsGen e (st1.kidsGen e + 1) } : St V) R :=
        h2.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact (destroyKids_ok g hrm _ e _ h3).1

theorem unsusp_ok {R : List Nat} (e : Nat) (st : St V) (h : InvR g st R) (ht : TraceAt g st e) :
    InvR g { st with susp := fset st.susp e false } R := by
  obtain ⟨a, b, c, d, f⟩ := h
  refine ⟨a, b, fun x hx hl => c x hx hl, ?_, f⟩
  refine ⟨d.ver, d.ghost, d.conn, d.clean, fun x hdx hsx hran => ?_, fun x hdx hsx hran => ?_, d.ran⟩
  · by_cases hxe : x = e
    · subst hxe; exact (ht hdx hran).1
    · simp only [fset_ne _ _ hxe] at hsx; exact d.trace x hdx hsx hran
  · by_cases hxe : x = e
    · subst hxe; exact (ht hdx hran).2
    · simp only [fset_ne _ _ hxe] at hsx; exact d.exact x hdx hsx hran

theorem resumeOwned_ok (hgr : g.Acyclic) (hrm : g.Std) (e : Nat) (st : St V)
    (h : InvR g st st.held) : InvR g (resumeOwned g e st) (resumeOwned g e st).held := by
  unfold resumeOwned
  split
  · rename_i hc
    obtain ⟨_, hde, he⟩ := hc
    obtain ⟨a, _, _, d⟩ := runEffect_ok g hgr hrm _ e st (st.held.filter (· ≠ e)) rfl he
      (h.mono g (fun x hx => by
        by_cases hxe : x = e
        · subst hxe; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simp [hxe]⟩)))
    exact (unsusp_ok g e _ a d).of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact h

theorem destroyTop_ok (hrm : g.Std) {R : List Nat} (e : Nat) (st : St V) (h : InvR g st R) :
    InvR g (destroyTop g e st) R := by
  unfold destroyTop
  split
  · exact h
  · rename_i hd
    exact (destroy_ok g hrm _ e st R rfl h (by simpa using hd)).1

theorem init_ok (vals : Nat → V) : Inv g (init g vals) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i; simp [init]
  · intro j; simp [init]
  · intro x d hd; simp [init] at hd
  · intro x d hd; simp [init] at hd
  · intro x d hd; simp [init] at hd
  · intro x v hv; simp [init] at hv
  · intro x hx; simp [init] at hx
  · intro x _; exact Or.inl (by simp [init])
  · intro x hx; simp [init] at hx
  · intro x _; simp [init]
  · intro x d hd; simp [init] at hd
  · intro x hx; simp [init] at hx
  · intro e he hl
    simp only [init] at he hl ⊢
    split at he
    · rename_i h; exact ⟨h.1, Or.inl (by simp [List.mem_filter, h.1, h.2])⟩
    · exact absurd rfl he
  · exact ⟨fun e d hd => by simp [init] at hd, fun e d hd => by simp [init] at hd,
      fun e _ d hd => by simp [init] at hd, fun e he hde hcl _ => by simp [init] at hde hcl; simp_all,
      fun e _ _ hran => by simp [init] at hran, fun e _ _ hran => by simp [init] at hran,
      fun e he hde hst _ => by simp [init] at hde hst; simp_all⟩
  · intro e he; simp [init]; omega

/-! ### The instrumentation `held` -/

theorem set_held (st : St V) (i : Nat) (v : V) : (set g st i v).held = st.held := by
  unfold set
  split
  · rfl
  · rfl

theorem runTd_held : ∀ (p : Eff V) (st : St V), (runTd g p st).held = st.held
  | .done, _ => rfl
  | .read _ _, st => by simp only [runTd]; exact runTd_held _ st
  | .readU _ _, st => by simp only [runTd]; exact runTd_held _ st
  | .throw, _ => rfl
  | .write i v next, st => by
    simp only [runTd]; rw [runTd_held next]; exact set_held g st i v

theorem runTeardown_held (d : Bool) (e : Nat) (st : St V) : (runTeardown g d e st).held = st.held := by
  unfold runTeardown
  split
  · rfl
  · rw [runTd_held]

theorem destroy_held : ∀ (n e : Nat) (st : St V), g.nEff - e = n → (destroy g e st).held = st.held := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroy_eq]
  have hk : (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st).held = st.held := by
    unfold destroyKids
    exact foldl_induct (I := fun (a : St V) => a.held = st.held) _ _ rfl (by
      intro b c hc hb
      dsimp only
      split
      · have := ((mem_children g).mp hc)
        rw [ih (g.nEff - c) (by omega) c b rfl]; exact hb
      · exact hb)
  unfold destroyTail
  show (runTeardown g true e _).held = st.held
  rw [runTeardown_held]; exact hk

theorem destroyKids_held (P : Nat → Bool) (e : Nat) (st : St V) :
    (destroyKids g P e st).held = st.held := by
  unfold destroyKids
  exact foldl_induct (I := fun (a : St V) => a.held = st.held) _ _ rfl (by
    intro b c _ hb
    split
    · rw [destroy_held g _ c b rfl]; exact hb
    · exact hb)

theorem destroyTop_held (e : Nat) (st : St V) : (destroyTop g e st).held = st.held := by
  unfold destroyTop
  split
  · rfl
  · exact destroy_held g _ e st rfl

theorem createTop_ok {R : List Nat} (e : Nat) (st : St V) (h : InvR g st R) :
    InvR g (createTop g e st) R := by
  unfold createTop
  split
  · rename_i hc; exact fresh_user_ok g e st h hc.2.2
  · exact h

theorem createTop_held (e : Nat) (st : St V) : (createTop g e st).held = st.held := by
  unfold createTop
  split <;> rfl

theorem pause_held (e : Nat) (st : St V) : (pause g e st).held = st.held := by
  unfold pause
  split
  · rfl
  · obtain ⟨I, h1, _⟩ := pauseRec_shape g _ e { st with paused := fset st.paused e true } rfl
    rw [h1]

theorem resumeRec_held (top : Nat) : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    (resumeRec g top e st).held = st.held := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [resumeRec_eq]
  split
  · rfl
  · refine foldl_induct (I := fun (a : St V) => a.held = st.held) _ _ ?_ ?_
    · split
      · split <;> rfl
      · rfl
    · intro a c hc h1
      have := (mem_children g).mp hc
      rw [ih (g.nEff - c) (by omega) c a rfl]; exact h1

theorem resume_held (e : Nat) (st : St V) : (resume g e st).held = st.held :=
  resumeRec_held g e _ e _ rfl

theorem suspend_held (e : Nat) (st : St V) : (suspend g e st).held = st.held := by
  unfold suspend
  split
  · rfl
  · split
    · rfl
    · rename_i p _
      dsimp only
      rw [destroyKids_held]
      exact runTd_held g p _

/-- The invariant of the reachable states: `Inv`, except that the effects that a dropped batch
  left (`held`, step 3.b of sec-flushbatch: a flush stopped by the round limit or ended by an
  exception that no error boundary handled) may be missing from the schedule
  (reactivity.error.effect-no-boundary-ends-flush). -/
def InvH (st : St V) : Prop := InvR g st st.held

theorem InvH.invF {st : St V} (h : InvH g st) : InvF g st :=
  InvR.toExc g (h.mono g (fun _ hx => List.mem_append_left _ hx))

/-- The state at the start of a flush. -/
theorem InvF.start {st : St V} (h : InvH g st) :
    InvF g { st with flushing := true, tview := st.prev, mid := false, exc := false } := by
  unfold InvF excR; simp only [Bool.false_eq_true, ite_false, List.append_nil]
  exact InvR.of_eq g h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem InvF.invH {st : St V} (h : InvF g st) (hm : st.mid = false) (hx : st.exc = false) :
    InvH g st := by
  have : excR g st (st.held ++ if st.mid = true then userList g else []) = st.held := by
    simp [excR, hm, hx]
  unfold InvF at h; rw [this] at h; exact h

/-! ### Reachable states -/

/-- The states reachable from an initial state by the operations of the model, performed outside
  any flush and any reaction (sec-reactivity-agent-state): Set (sec-set), Get (sec-get), Flush
  (sec-flush; completed, stopped by the round limit, or ended by an exception of an effect that
  no error boundary handled, sec-flushbatch), the destruction of an
  effect (sec-destroyeffect: `$effect.root` cleanup, `unmount`, the end of the outros of a paused
  subtree), the creation of a top-level effect (sec-createeffect), PauseEffect (sec-pauseeffect),
  ResumeEffect (sec-resumeeffect), and the suspension and resumption of an effect owned by a
  derived (sec-suspendownedeffects, sec-resumeownedeffects). -/
inductive Reachable (g : Graph V) : St V → Prop
  | init (vals : Nat → V) : Reachable g (init g vals)
  | set {st : St V} (i : Nat) (v : V) : Reachable g st → Reachable g (set g st i v)
  | get {st : St V} (s : Sig) : Reachable g st → Reachable g { st with ds := (get g st.src s st.ds).1 }
  | flushOk {st st' : St V} (n : Nat) : Reachable g st → flush g n st = .ok st' → Reachable g st'
  | flushDepth {st st' : St V} (n : Nat) : Reachable g st → flush g n st = .depthExceeded st' →
      Reachable g st'
  | flushError {st st' : St V} (n : Nat) : Reachable g st → flush g n st = .error st' →
      Reachable g st'
  | destroy {st : St V} (e : Nat) : Reachable g st → Reachable g (destroyTop g e st)
  | createTop {st : St V} (e : Nat) : Reachable g st → Reachable g (createTop g e st)
  | pause {st : St V} (e : Nat) : Reachable g st → Reachable g (pause g e st)
  | resume {st : St V} (e : Nat) : Reachable g st → Reachable g (resume g e st)
  | suspend {st : St V} (e : Nat) : Reachable g st → Reachable g (suspend g e st)
  | resumeOwned {st : St V} (e : Nat) : Reachable g st → Reachable g (resumeOwned g e st)

/-- **The invariants hold in every reachable state.** -/
theorem reachable_inv (hgr : g.Acyclic) (hrm : g.Std) {st : St V}
    (h : Reachable g st) : InvH g st := by
  induction h with
  | init vals => exact init_ok g vals
  | @set st i v _ ih =>
    show InvR g _ _; rw [set_held]; exact set_invR g ih i v
  | @get st s _ ih =>
    obtain ⟨hg, hc, hs, he, hout⟩ := ih
    obtain ⟨g1, c1, t1⟩ := get_ok g hgr hrm hg hc s
    exact ⟨g1, c1, hs, he.dop t1, hout⟩
  | @flushOk st st' n _ hf ih =>
    obtain ⟨a, _, c, d⟩ := flush_ok_props g (InvF g) (fun st h => step_ok g hgr hrm st h)
      (fun st b t p h => InvF.view g h b t p) n st st' (InvF.start g ih) hf
    exact a.invH g c d
  | @flushDepth st st' n _ hf ih =>
    exact flush_depth_props g (InvF g) (fun st h => step_ok g hgr hrm st h)
      (InvH g) (fun st h => InvR.drop g h) (fun st b t p h => InvR.view g h b t p) n st st'
      (InvF.start g ih) hf
  | @flushError st st' n _ hf ih =>
    exact flush_error_props g (InvF g) (fun st h => step_ok g hgr hrm st h)
      (InvH g) (fun st h => InvR.dropE g h) (fun st b t p h => InvR.view g h b t p) n st st'
      (InvF.start g ih) hf
  | @destroy st e _ ih =>
    show InvR g _ _; rw [destroyTop_held]; exact destroyTop_ok g hrm e _ ih
  | @createTop st e _ ih =>
    show InvR g _ _; rw [createTop_held]; exact createTop_ok g e _ ih
  | @pause st e _ ih =>
    show InvR g _ _; rw [pause_held]; exact pause_ok g e _ ih
  | @resume st e _ ih =>
    show InvR g _ _; rw [resume_held]; exact resume_ok g e _ ih
  | @suspend st e _ ih =>
    show InvR g _ _; rw [suspend_held]; exact suspend_ok g hrm e _ ih
  | resumeOwned e _ ih => exact resumeOwned_ok g hgr hrm e _ ih

end

end SvelteReactivity
