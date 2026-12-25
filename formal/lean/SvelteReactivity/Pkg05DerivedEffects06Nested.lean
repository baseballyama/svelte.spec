/-
  Annex D.1, package 05-derived-effects-06: an existing pre effect nested in a user effect
  (req effect.pre.immediate, last sentence), on the base machine.

  * `stale_runs_in_phase1`: a pre effect of which a dependency changed runs in the first phase of
    the round.
  * `nested_pre_first`: so it runs before the user effect that contains it, whose run destroys it and
    creates a new one, which runs in that run's segment.

  Clause references: sec-effect-ordering, sec-traverseeffecttree, sec-runeffect, sec-createeffect.
-/
import SvelteReactivity.Pkg05DerivedEffects06Self

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity

variable {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V) (Q : St V → List Nat)

/-- **A pre effect of which a dependency changed runs in the first phase** (req effect.pre.immediate,
  sec-effect-ordering). Let a round start at `st`, let `p` be a live effect that is not a user
  effect, and let a source that the last run of `p` read have a newer version than the one that `p`
  recorded (`set_newer`: every write that changes the source gives it one). Then the traversal runs
  `p` (or an effect before it destroys it), unless an exception ends the traversal. -/
theorem stale_runs_in_phase1 (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (hi : InvF g st) {p : Nat}
    (hk : g.kind p ≠ .user) (hl : st.live p = true) (hf : p ∉ st.failed) {d : Dep V} {i : Nat}
    (hd : d ∈ st.effDeps p) (hs : d.sig = .src i) (hv : d.ver < st.src.ver i) (hx : (pass g st).exc = false) :
    Touched p (phase1 g st) := by
  simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
  have hlt : p < g.nEff := by
    apply Classical.byContradiction
    intro hn
    have := hi.2.2.2.2 p (by omega)
    rw [hl.1] at this; cases this
  have hm : p ∈ travList g := by simp [travList, List.mem_filter, hlt, hk]
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hm
  have hvis := Visits.trav (g := g) (Q := fun _ => []) (st := st) hsplit
  have hpass : pass g st = l2.foldl (visit g) (visit g (l1.foldl (visit g) { st with sched := [], again := false }) p) := by
    unfold pass; rw [hsplit]; simp
  obtain ⟨S1, f1, _⟩ := foldl_visit_segs g l1 { st with sched := [], again := false }
  have h0 : Fe [] st { st with sched := [], again := false } := Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
  have fb := h0.trans f1.fe
  generalize l1.foldl (visit g) { st with sched := [], again := false } = b at hvis hpass f1 fb
  obtain ⟨L, f2, hL⟩ := visit_seg g b p
  obtain ⟨S2, f3, _⟩ := foldl_visit_segs g l2 (visit g b p)
  rw [← hpass] at f3
  have hev : phase1 g st = flat S1 ++ L ++ flat S2 := by
    unfold phase1
    rw [f3.ev, f2.ev, fb.ev]; simp
  rw [hev, touched_append, touched_append]
  apply Classical.byContradiction
  intro hn
  simp only [not_or] at hn
  obtain ⟨⟨ht1, ht2⟩, _⟩ := hn
  -- the traversal reaches `p` without an exception
  have hbx : b.exc = false := by
    cases hb : b.exc
    · rfl
    · have hsame : ∀ (l : List Nat) (a : St V), a.exc = true → (l.foldl (visit g) a).exc = true := by
        intro l
        induction l with
        | nil => intro a h; exact h
        | cons x l ih => intro a h; exact ih _ (by unfold visit; simp [h])
      have hb1 : (visit g b p).exc = true := by unfold visit; simp [hb]
      have := hsame l2 _ hb1
      rw [← hpass, hx] at this; cases this
  have hvb : VB st := hi.1.srcVer
  have keep := fb.eff hvb p hl.1 (by simpa using ht1)
  obtain ⟨_, R, hib⟩ := visits_inv g (fun _ => []) hgr hrm hi hvis hbx
  obtain ⟨hg, hc, hsc, hef, hout⟩ := hib
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := isDirtyEff_ok g hgr hrm b p hg hc hef
  have hlb : b.live p = true := by simp [St.live, keep.dead, keep.inert, hl.2]
  -- so `p` is dirty there
  have hdirty : (isDirtyEff g b p).1 = true := by
    cases hr : (isDirtyEff g b p).1
    · exfalso
      have hcl := p8 hr
      have hlf := isDirtyEff_life g b p
      have hde : (isDirtyEff g b p).2.dead p = false := by rw [St.life_dead hlf]; exact keep.dead
      have hfe := (isDirtyEff_fr g b p).fe
      have k2 := hfe.eff (fb.vb hvb) p keep.dead (by unfold Touched; simp)
      have := ((p4.clean p hlt hde hcl (fun h => hf (keep.failed.mp (k2.failed.mp h)))).2 d
        (by rw [k2.deps, keep.deps]; exact hd)).1
      rw [p1, hs] at this
      have h1 : b.src.ver i = d.ver := this
      have h2 := fb.ver hvb i
      omega
    · rfl
  -- and the visit runs it
  rcases hL with rfl | ⟨⟨Q, c, L2, rfl, _⟩, _⟩
  · have hvs : visit g b p = runEffect g p (isDirtyEff g b p).2 := by
      unfold visit; simp [hbx, hlb, hdirty]
    obtain ⟨L', f4, Q, c, L2, rfl, _⟩ := runEffect_seg g _ p (isDirtyEff g b p).2 rfl
      (by rw [St.life_dead (isDirtyEff_life g b p)]; exact keep.dead)
    rw [← hvs] at f4
    have h1 := f2.ev
    have h2 := f4.ev
    rw [(isDirtyEff_fr g b p).ev] at h2
    rw [h2] at h1
    simp at h1
  · exact ht2 (.inl ⟨c, by simp⟩)

/-- **A pre effect nested in a user effect** (req effect.pre.immediate). When a source that both the
  user effect `u` and the pre effect `p` in it depend on changed, the existing `p` runs in the first
  phase of the round, unless an effect before it destroys it; every run of `u` in the round comes
  after that phase; and a run of `p` after it is that of a new effect, which a user effect that ran
  before created. -/
theorem nested_pre_first (hgr : g.Acyclic) (hrm : g.Std) (hp : Preorder g) {st : St V} (hi : InvF g st) {p u : Nat}
    (hk : g.kind p ≠ .user) (hu : g.kind u = .user) (hl : st.live p = true) (hf : p ∉ st.failed) {d : Dep V} {i : Nat}
    (hd : d ∈ st.effDeps p) (hs : d.sig = .src i) (hv : d.ver < st.src.ver i) (hx : (pass g st).exc = false) :
    (step g Q st).ev = st.ev ++ (phase1 g st ++ phase2 g Q st) ∧
    Touched p (phase1 g st) ∧ (∀ b, Event.run u b ∉ phase1 g st) ∧
    ∀ A b B, phase2 g Q st = A ++ .run p b :: B →
      ∃ A1 w c A2, A = A1 ++ .run w c :: A2 ∧ g.kind w = .user ∧ Event.create p ∈ A2 := by
  obtain ⟨h1, h2, _, h4⟩ := order_pre_before_user g Q hp st
  exact ⟨h1, stale_runs_in_phase1 g hgr hrm hi hk hl hf hd hs hv hx, fun b hb => h2 u b hb hu,
    fun A b B h => h4 A p b B h hk⟩

end SvelteReactivity.Pkg05DerivedEffects06
