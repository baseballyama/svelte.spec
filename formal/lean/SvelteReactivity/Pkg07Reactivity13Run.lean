/-
  Annex D.1, package 07-reactivity-13: the invariant and the operations of runs: the start and the end of a run, the
  creation of an effect, its place in the tree, and pauses.

  Clause references: sec-createeffect, sec-runeffect, sec-updatereaction, sec-weakenpreviousmarks, sec-pauseeffect,
  sec-resumeeffect, sec-isdirty.
-/
import SvelteReactivity.Pkg07Reactivity13Inv

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)

variable {V X R : Type}

def Non : Nat → Prop := fun _ => False

theorem shp_ex {st : TS V X R} {x : Nat} : (∃ s, st.shp x = some s) ↔ ∃ r, st.effs x = some r :=
  ⟨fun ⟨_, h⟩ => let ⟨r, h1, _⟩ := shp_inv h; ⟨r, h1⟩, fun ⟨_, h⟩ => ⟨_, shp_some h⟩⟩

/-- Coverage does not depend on ActiveEffect, the runs, the sources and deriveds, the events. A mark can disappear if no
  open effect was `Due` through it. -/
theorem Cov.unmark {A H H' : Nat → Prop} {a b : TS V X R} (c : Cov A H a) (hs : b.shp = a.shp) (hn : ∀ x, NC b x → NC a x)
    (hb : ∀ p x, Br a.shp p → NC a p → Kid a.shp p x → NC b p) (hq : ∀ x, (∃ s, a.shp x = some s ∧ s.k = .branch) → NC a x → NC b x ∨ ∀ y, ¬ Kid a.shp x y)
    (h1 : b.sched = a.sched) (h2 : b.unproc = a.unproc) (h3 : b.frames = a.frames) (h4 : b.fresh = a.fresh) (h5 : b.nfl = a.nfl)
    (hh : ∀ x, NC b x → H x → H' x) : Cov A H' b := by
  have hex : ∀ x, Ex a x → Ex b x := fun x => by unfold Ex; rw [hs, h4, h5]; exact id
  have key : ∀ x, Due A a x → Open b.shp x → Due A b x ∨ ((∀ y, ¬ Kid a.shp x y) ∧ ¬ NC b x) := by
    intro x h
    refine h.lift (b := b) (Q := fun x => Due A b x ∨ ((∀ y, ¬ Kid a.shp x y) ∧ ¬ NC b x)) (fun y oy hb' => ?_) (fun p y oy hky _ k1 k2 => ?_)
    · rcases hb' with k | k | k | ⟨f, hf, q, hq', k1, k2⟩ | ⟨k1, k2, k3⟩
      · exact .inl (.base (.inl k))
      · exact .inl (.base (.inr (.inl (hex y k))))
      · exact .inl (.base (.inr (.inr (.inl (by rw [h3]; exact k)))))
      · exact .inl (.base (.inr (.inr (.inr (.inl ⟨f, by rw [h3]; exact hf, q, hq', by rw [hs]; exact k1, k2⟩)))))
      · by_cases hny : NC b y
        · exact .inl (.base (.inr (.inr (.inr (.inr ⟨by rw [hs]; exact k1, hny, by unfold InQ InU at *; rw [h1, h2]; exact k3⟩)))))
        · exact .inr ⟨(hq y k1 k2).resolve_left hny, hny⟩
    · rcases k2 (oy.kid (hs ▸ hky)) with k | ⟨k, _⟩
      · exact .inl (.down (hs ▸ hky) k (fun hbr => hb p y (hs ▸ hbr) (k1 (hs ▸ hbr)) hky))
      · exact absurd hky (k y)
  intro x hx o hnc
  rcases c x (fun h => hx (hh x hnc h)) (hs ▸ o) (hn x hnc) with h | ⟨k1, k2⟩
  · exact (key x h o).elim .inl (fun h => absurd hnc h.2)
  · exact .inr ⟨hs ▸ k1, by unfold Que InQ InU at *; rw [h1, h2, h3]; exact k2⟩

/-- Coverage depends on the shape, the marks and the lists only. -/
theorem Cov.sameQ {A H : Nat → Prop} {a b : TS V X R} (c : Cov A H a) (hs : b.shp = a.shp) (hn : ∀ x, NC b x ↔ NC a x)
    (h1 : b.sched = a.sched) (h2 : ∀ x, InU b x ↔ InU a x) (h3 : b.frames = a.frames) (h4 : b.fresh = a.fresh) (h5 : b.nfl = a.nfl) : Cov A H b := by
  have hq : ∀ x, InQ a x → InQ b x := fun x h => h.imp (by rw [h1]; exact id) (h2 x).mpr
  intro x hx o hnc
  rw [hs] at o ⊢
  refine (c x hx o ((hn x).mp hnc)).imp (fun h => h.mono hs (fun p _ => (hn p).mpr) (fun y _ hb => .base ?_) o) (fun ⟨k1, k2⟩ => ⟨k1, k2.imp (hq x) (by rw [h3]; exact id)⟩)
  rcases hb with k | k | k | k | ⟨k1, k2, k3⟩
  · exact .inl k
  · exact .inr (.inl (by unfold Ex; rw [hs, h4, h5]; exact k))
  · exact .inr (.inr (.inl (by rw [h3]; exact k)))
  · exact .inr (.inr (.inr (.inl (by rw [hs, h3]; exact k))))
  · exact .inr (.inr (.inr (.inr ⟨by rw [hs]; exact k1, (hn y).mpr k2, hq y k3⟩)))

theorem Tree.of {E : Nat → Prop} {a b : TS V X R} (t : Tree E a) (hs : b.shp = a.shp) (hn : b.next = a.next) (hf : b.fresh = a.fresh) (hl : b.nfl = a.nfl)
    (h1 : ∀ x, b.act = some x → x < a.next) (h2 : ∀ f ∈ b.stk, f.e < a.next ∧ ∀ x, f.sact = some x → x < a.next) : Tree E b := by
  constructor
  · rw [hs, hn]; exact t.lt
  · rw [hs]; exact t.par
  · rw [hs]; exact t.top
  · rw [hs]; exact t.kid
  · rw [hs, hf]; exact t.att
  · rw [hs]; exact t.own
  · rw [hs, hf, hl]; exact t.frs
  · rw [hn]; exact h1
  · rw [hn]; exact h2

theorem ki_eq {a b : TS V X R} (h : b.shp = a.shp) : ∀ x s, a.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k := fun _ s hs => ⟨s, by rw [h]; exact hs, rfl⟩

theorem Bat.of {a b : TS V X R} (u : Bat a) (h1 : b.cur = a.cur) (h2 : b.sched = a.sched) (h3 : b.unproc = a.unproc) (h4 : b.view = a.view)
    (h5 : b.frames = a.frames) (h6 : b.bn = a.bn)
    (h7 : ∀ x s, a.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k) : Bat b := by
  obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := u
  have hn : ∀ x, NonR a.shp x → NonR b.shp x := fun x ⟨s, h1, h2⟩ => let ⟨s', h3, h4⟩ := h7 x s h1; ⟨s', h3, by rw [h4]; exact h2⟩
  have ht : ∀ x, Rt a.shp x → Rt b.shp x := fun x ⟨s, h1, h2⟩ => let ⟨s', h3, h4⟩ := h7 x s h1; ⟨s', h3, by rw [h4]; exact h2⟩
  constructor
  · rw [h1, h2, h3]; exact u1
  · rw [h1, h4, h3]; exact u2
  · rw [h5, h1, h4]; exact u3
  · rw [h5, h6]; exact u4
  · rw [h1, h6]; exact u6
  · rw [h3]; exact fun x s hx => ⟨(u7 x s hx).1, hn x (u7 x s hx).2⟩
  · rw [h5]; exact fun f hf => ⟨fun x hx => hn x ((u8 f hf).1 x hx), fun x hx => ht x ((u8 f hf).2 x hx)⟩

theorem arOk_mem {σ τ : Nat → Option Shp} : ∀ {l : List (Fr V X)} {a : Option Nat}, (∀ f ∈ l, Br τ f.e → Br σ f.e) → ArOk σ a l → ArOk τ a l
  | [], _, _, _ => trivial
  | f :: _, _, h, k => ⟨fun hb => k.1 (h f (by simp) hb), arOk_mem (fun f hf => h f (by simp [hf])) k.2⟩

section
variable [Inhabited V] [DecidableEq V] [Keep V X] {g : G V X R}

/-! ### The start of a run -/

theorem startRun_inv {E A H : Nat → Prop} {T : Nat → Prop} {e : Nat} {a0 : Option Nat} {r : Ef V X} {st : TS V X R} (hr : st.effs e = some r)
    (h0 : ∀ a, a0 = some a → a < st.next) (hk : r.k.br = true → ∀ y, ¬ Kid st.shp e y) (i : Inv g.x E A (fun x => H x ∨ x = e) st) :
    Inv g.x E A H (startRun e a0 st) ∧ Ctx T st (startRun e a0 st) ∧ stkE (startRun e a0 st) = e :: stkE st := by
  unfold startRun; rw [hr]; dsimp only
  generalize hb : ({ st with
    effs := oset st.effs e { r with st := .clean, left := none, runs := r.runs + 1 }, stk := ⟨e, [], [], st.d.wv, a0, st.ar⟩ :: st.stk, act := some e,
    ar := if r.k.br = true then none else some e, ev := st.ev ++ [.start e] } : TS V X R) = b
  have he : ∀ x, b.effs x = if x = e then some { r with st := .clean, left := none, runs := r.runs + 1 } else st.effs x := by
    intro x; rw [← hb]; simp only [oset]
  have hs : b.shp = st.shp := by
    funext x; unfold TS.shp; rw [he]; split
    · rename_i h; subst h; rw [hr]; rfl
    · rfl
  have hn : ∀ x, NC b x ↔ NC st x ∧ x ≠ e := by
    intro x; unfold NC; rw [he]; split
    · rename_i h; simp [h]
    · rename_i h; simp [h]
  have hbr : Br st.shp e → r.k.br = true := by rintro ⟨s, h1, h2⟩; rw [shp_some hr] at h1; cases h1; exact h2
  refine ⟨⟨i.tree.of hs (by rw [← hb]) (by rw [← hb]) (by rw [← hb]) (fun x hx => ?_) (fun f hf => ?_),
    i.bat.of (by rw [← hb]) (by rw [← hb]) (by rw [← hb]) (by rw [← hb]) (by rw [← hb]) (by rw [← hb]) (ki_eq hs), ⟨by rw [← hb]; exact i.vl.dr, ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨.same (by rw [← hb]), by rw [← hb]; exact id, by rw [← hb], by rw [← hb]; exact Nat.le_refl _, by rw [← hb]; exact Nat.le_refl _, fun x s h => ⟨s, by rw [hs]; exact h, rfl, fun _ => rfl⟩, ?_⟩, by rw [← hb]; rfl⟩
  · rw [← hb] at hx; cases hx; exact i.vl.lt _ r hr
  · rw [← hb] at hf
    rcases List.mem_cons.mp hf with hf | hf
    · subst hf; exact ⟨i.vl.lt _ r hr, h0⟩
    · exact i.tree.sact f hf
  · intro x q hq hd hbq hsx
    have hsx : x ∉ e :: stkE st := by rw [← hb] at hsx; exact hsx
    rw [he, ite_eq_right (fun h => hsx (by simp [h]))] at hq
    have := i.vl.val x q hq hd hbq (fun h => hsx (List.mem_cons_of_mem _ h))
    rw [← hb]; exact this
  · intro x q hq hbq
    rw [he] at hq; split at hq
    · rename_i h; subst h; cases hq; exact i.vl.dp.bd x r hr hbq
    · exact i.vl.dp.bd x q hq hbq
  · rw [hs, ← hb]
    exact ⟨fun h => ⟨by simp [hbr h], rfl⟩, i.vl.dp.ar⟩
  · intro x q hq
    have : b.next = st.next := by rw [← hb]
    rw [this]; rw [he] at hq; split at hq
    · rename_i h; subst h; exact i.vl.lt x r hr
    · exact i.vl.lt x q hq
  · refine i.cov.unmark hs (fun x h => ((hn x).mp h).1) (fun p x h1 h2 h3 => (hn p).mpr ⟨h2, fun h => hk (hbr (h ▸ h1)) x (h ▸ h3)⟩) (fun x ⟨s, h1, h2⟩ h3 => ?_)
      (by rw [← hb]) (by rw [← hb]) (by rw [← hb]) (by rw [← hb]) (by rw [← hb]) (fun x h1 h2 => h2.resolve_right ((hn x).mp h1).2)
    by_cases h : x = e
    · subst h; exact .inr (hk (hbr ⟨s, h1, by rw [h2]; rfl⟩))
    · exact .inl ((hn x).mpr ⟨h3, h⟩)
  · intro c _ _ hq q hq' hbq
    have hu : InU b c ↔ InU st c := by unfold InU; rw [← hb]
    rw [hu]
    rw [he] at hq'; split at hq'
    · rename_i h; subst h; cases hq'; exact ⟨by simp [Ef.status], (hq r hr hbq).2⟩
    · exact hq q hq' hbq

/-! ### IsDirty -/

variable (hg : g.x.Acyclic)
include hg

/-- IsDirty (sec-isdirty): if it is false, the effect has no mark any more. -/
theorem isDirty_inv {A H : Nat → Prop} {T : Nat → Prop} {e : Nat} {r : Ef V X} {st : TS V X R} (hr : st.effs e = some r) (hb : r.k.br = false)
    (i : Inv g.x Non A (fun x => H x ∨ x = e) st) :
    Ctx T st (isDirty g e st).2 ∧ Ks st (isDirty g e st).2 ∧ (isDirty g e st).2.shp = st.shp ∧ (isDirty g e st).2.act = st.act ∧ (isDirty g e st).2.stk = st.stk ∧ Inv g.x Non A (fun x => H x ∨ x = e) (isDirty g e st).2 ∧
      ((isDirty g e st).1 = false → Inv g.x Non A H (isDirty g e st).2) := by
  have hnc : r.st = .clean → Inv g.x Non A H st := fun hc => i.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun x _ hn h => h.resolve_right (fun h => by
    subst h; obtain ⟨q, k1, k2⟩ := hn; rw [hr] at k1; cases k1; exact k2 hc))
  unfold isDirty; rw [hr]; dsimp only
  split
  · rename_i hc; exact ⟨.refl _ _, .refl _, rfl, rfl, rfl, i, fun _ => hnc (Classical.byContradiction (fun h => h ((status_nc h).symm.trans hc)))⟩
  · exact ⟨.refl _ _, .refl _, rfl, rfl, rfl, i, fun h => by cases h⟩
  · rename_i hm
    obtain ⟨c1, c2, c3⟩ := XM.checkDepsE_ok g.mg hg r.deps st.d i.vl.dr
    generalize XM.checkDepsE g.mg r.deps st.d = c at c1 c2 c3 ⊢
    have u : Up T st { st with d := c.2 } := d_up c.2 st T
    have v : UpV g.x T st { st with d := c.2 } := .of i.vl u c1 c2 (u.dp ⟨rfl, rfl⟩ i.vl.dp)
    have i1 := v.inv i
    split
    · exact ⟨u.ctx, ⟨rfl, rfl⟩, rfl, rfl, rfl, i1, fun h => by cases h⟩
    · rename_i hf
      have hf : c.1 = false := by simpa using hf
      have u2 := upE_sh (e := e) (f := fun r => { r with st := St.clean, left := none }) (fun _ => rfl) { st with d := c.2 }
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := upE_rest e (fun r => { r with st := .clean, left := none }) { st with d := c.2 }
      have he := upE_eff e (fun r => { r with st := St.clean, left := none }) { st with d := c.2 }
      have hk : Ks { st with d := c.2 } (upE e (fun r => { r with st := .clean, left := none }) { st with d := c.2 }) := by unfold upE; split <;> exact .refl _
      have hstk : (upE e (fun r => { r with st := .clean, left := none }) { st with d := c.2 }).stk = st.stk := by unfold upE; split <;> rfl
      generalize upE e (fun r => { r with st := .clean, left := none }) { st with d := c.2 } = b at u2 r1 r2 r3 r4 r5 r6 r7 r8 he hk hstk ⊢
      have he : ∀ x, b.effs x = if x = e then some { r with st := .clean, left := none } else st.effs x := by
        intro x; rw [he]; split
        · show Option.map _ (st.effs e) = _; rw [hr]; rfl
        · rfl
      have hs' : b.shp = st.shp := u2.shp
      have hn : ∀ x, NC b x ↔ NC st x ∧ x ≠ e := by
        intro x; unfold NC; rw [he]; split
        · rename_i h; simp [h]
        · rename_i h; simp [h]
      have hbr : ¬ Br st.shp e := by rintro ⟨s, h1, h2⟩; rw [shp_some hr] at h1; cases h1; have h2 : r.k.br = true := h2; rw [hb] at h2; cases h2
      have inv : ∀ H', (∀ x, NC b x → (H x ∨ x = e) → H' x) → Inv g.x Non A H' b := by
        intro H' hH
        refine ⟨u2.tree i1.tree, i1.bat.of r5 r1 r2 r6 r3 r7 (ki_eq hs'), ⟨by rw [r8]; exact c1, fun x q hq hd hbq hsx => ?_, ⟨fun x q hq hbq => ?_, ?_⟩, fun x q hq => ?_⟩, ?_⟩
        · rw [he] at hq; split at hq
          · rename_i h; subst h; cases hq
            have := (i.vl.val x r hr hd hb (fun h => hsx (u2.stkE ▸ h))).1
            rw [hm] at this
            exact ⟨.inl (this.resolve_right (by simp)), fun _ => .inr (.inl (by rw [r8]; exact c3 hf))⟩
          · have := i1.vl.val x q hq hd hbq (by rw [← u2.stkE]; exact hsx)
            unfold InU at *; rw [r2, r8]; exact this
        · rw [he] at hq; split at hq
          · rename_i h; subst h; cases hq; exact i.vl.dp.bd x r hr hbq
          · exact i.vl.dp.bd x q hq hbq
        · rw [hs', hk.1]; exact arOk_congr hk.2 i.vl.dp.ar
        · rw [u2.next]; rw [he] at hq; split at hq
          · rename_i h; subst h; exact i.vl.lt x r hr
          · exact i.vl.lt x q hq
        · exact i1.cov.unmark hs' (fun x h => ((hn x).mp h).1) (fun p x h1 h2 h3 => (hn p).mpr ⟨h2, fun h => hbr (h ▸ h1)⟩)
            (fun x ⟨s, h1, h2⟩ h3 => .inl ((hn x).mpr ⟨h3, fun h => hbr (h ▸ ⟨s, h1, by rw [h2]; rfl⟩)⟩)) r1 r2 r3 u2.fresh u2.nfl hH
      refine ⟨u.ctx.trans ⟨.same r3, fun h => r4.trans h, u2.fresh, Nat.le_of_eq u2.nfl.symm, Nat.le_of_eq u2.next.symm, fun x s h => ⟨s, by rw [hs']; exact h, rfl, fun _ => rfl⟩, fun x _ _ hq q hq' hbq => ?_⟩,
        ⟨hk.1, hk.2⟩, hs', u2.act, hstk, inv _ (fun _ _ => id), fun _ => inv H (fun x h1 h2 => h2.resolve_right ((hn x).mp h1).2)⟩
      have hu : InU b x ↔ InU st x := by unfold InU; rw [r2]
      rw [hu]
      rw [he] at hq'; split at hq'
      · rename_i h; subst h; cases hq'; exact ⟨by simp [Ef.status], (hq r hr hbq).2⟩
      · exact hq q hq' hbq

omit hg

/-! ### The end of a run -/

/-- Replacing the marks `dirty` of one effect by `maybe-dirty` (WeakenPreviousMarks), its edges and its flags, while it runs. -/
theorem commit_inv {E A H : Nat → Prop} {f : Fr V X} {fs : List (Fr V X)} {r : Ef V X} {st : TS V X R} (td : Option (List (Nat × V))) (hst : st.stk = f :: fs)
    (hr : st.effs f.e = some r) (hd : r.dead = false) (i : Inv g.x E A H st) :
    let s1 := weaken f (upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st)
    Inv g.x E A H s1 ∧ Ctx (· = f.e) st s1 ∧ s1.stk = st.stk ∧ s1.act = st.act ∧ s1.ar = st.ar ∧ s1.d = st.d ∧
      (∃ q, s1.effs f.e = some q ∧ q.deps = f.acc ∧ q.ran = true ∧ q.dead = false ∧ q.k = r.k) ∧ (NC st f.e ↔ NC s1 f.e) := by
  intro s1
  -- the records and the lists afterwards
  obtain ⟨m, hm, hmu, hrest⟩ : ∃ m : St, (∀ x, s1.effs x = if x = f.e then some { r with deps := f.acc, ran := true, td := td, st := m } else st.effs x) ∧
      ((m = .clean ↔ r.st = .clean) ∧ (∀ x, InU s1 x ↔ InU st x) ∧ (∀ x s, (x, s) ∈ s1.unproc → (∃ s', (x, s') ∈ st.unproc ∧ (s = s' ∨ s = .maybe)))) ∧
      s1.sched = st.sched ∧ s1.frames = st.frames ∧ s1.coll = st.coll ∧ s1.cur = st.cur ∧ s1.view = st.view ∧ s1.bn = st.bn ∧ s1.d = st.d ∧
        s1.stk = st.stk ∧ s1.act = st.act ∧ s1.ar = st.ar ∧ s1.next = st.next ∧ s1.fresh = st.fresh ∧ s1.nfl = st.nfl := by
    have h0 : upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st = { st with effs := oset st.effs f.e { r with deps := f.acc, ran := true, td := td } } := by
      unfold upE; rw [hr]
    have hs1 : s1 = weaken f { st with effs := oset st.effs f.e { r with deps := f.acc, ran := true, td := td } } := by rw [← h0]
    rw [hs1]; unfold weaken; split
    · exact ⟨r.st, fun x => by simp only [oset], ⟨Iff.rfl, fun _ => Iff.rfl, fun x s h => ⟨s, h, .inl rfl⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨if r.st = .dirty then .maybe else r.st, fun x => ?_, ⟨?_, fun x => ?_, fun x s h => ?_⟩, ?_⟩
      · show (upE _ _ _).effs x = _
        rw [upE_eff]; simp only [oset]; split
        · simp
        · rfl
      · split
        · rename_i h; simp [h]
        · rfl
      · unfold InU; dsimp only
        simp only [List.mem_map]
        constructor
        · rintro ⟨s, p, h1, h2⟩
          split at h2
          · cases h2; exact ⟨p.2, h1⟩
          · cases h2; exact ⟨s, h1⟩
        · rintro ⟨s, h1⟩
          by_cases h : x = f.e ∧ s = .dirty
          · exact ⟨.maybe, (x, s), h1, by simp [h]⟩
          · exact ⟨s, (x, s), h1, by simp only [h]; simp⟩
      · dsimp only at h
        rw [List.mem_map] at h
        obtain ⟨p, h1, h2⟩ := h
        split at h2
        · cases h2; exact ⟨p.2, h1, .inr rfl⟩
        · cases h2; exact ⟨s, h1, .inl rfl⟩
      · unfold upE; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hm1, hm2, hm3⟩ := hmu
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := hrest
  clear_value s1
  have hs : s1.shp = st.shp := by
    funext x; unfold TS.shp; rw [hm]; split
    · rename_i h; subst h; rw [hr]; rfl
    · rfl
  have hn : ∀ x, NC s1 x ↔ NC st x := by
    intro x; unfold NC; rw [hm]; split
    · rename_i h; subst h; rw [hr]; simp [hm1]
    · rfl
  have hmem : f.e ∈ stkE st := by unfold stkE; rw [hst]; simp
  refine ⟨⟨i.tree.of hs q11 q12 q13 (by rw [q9]; exact i.tree.act) (by rw [q8]; exact i.tree.sact), ?_, ⟨by rw [q7]; exact i.vl.dr, fun x q hq hdq hbq hsx => ?_, ⟨fun x q hq hbq => ?_, by rw [hs, q8, q10]; exact i.vl.dp.ar⟩, fun x q hq => ?_⟩, ?_⟩,
    ⟨.same q2, fun h => q3.trans h, q12, Nat.le_of_eq q13.symm, Nat.le_of_eq q11.symm, fun x s h => ⟨s, by rw [hs]; exact h, rfl, fun _ => rfl⟩, fun c hc _ hq q hq' hbq => ?_⟩, q8, q9, q10, q7,
    ⟨{ r with deps := f.acc, ran := true, td := td, st := m }, by rw [hm, ite_eq_left rfl], rfl, rfl, hd, rfl⟩, (hn _).symm⟩
  · obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := i.bat
    have hem : st.unproc = [] → s1.unproc = [] := by
      intro h; cases hu : s1.unproc with
      | nil => rfl
      | cons p l => obtain ⟨s', h1, _⟩ := hm3 p.1 p.2 (by rw [hu]; simp); rw [h] at h1; cases h1
    constructor
    · rw [q4, q1]; exact fun h => ⟨(u1 h).1, hem (u1 h).2⟩
    · rw [q4, q5]; exact fun h => hem (u2 h)
    · rw [q2, q4, q5]; exact u3
    · rw [q2, q6]; exact u4
    · rw [q4, q6]; exact u6
    · intro x s h; obtain ⟨s', h1, h2⟩ := hm3 x s h
      rcases h2 with h2 | h2
      · rw [h2, hs]; exact u7 x s' h1
      · rw [h2, hs]; exact ⟨by simp, (u7 x s' h1).2⟩
    · rw [q2, hs]; exact u8
  · have hsx : x ∉ stkE st := by unfold stkE at *; rw [← q8]; exact hsx
    rw [hm, ite_eq_right (fun h : x = f.e => hsx (h ▸ hmem))] at hq
    rw [hm2, q7]; exact i.vl.val x q hq hdq hbq hsx
  · rw [hm] at hq; split at hq
    · cases hq
      have := i.vl.dp.ar; rw [hst] at this
      exact (this.1 ⟨_, shp_some hr, hbq⟩).2
    · exact i.vl.dp.bd x q hq hbq
  · rw [q11]; rw [hm] at hq; split at hq
    · rename_i h; subst h; exact i.vl.lt _ r hr
    · exact i.vl.lt x q hq
  · exact i.cov.sameQ hs hn q1 hm2 q2 q12 q13
  · rw [hm, ite_eq_right hc] at hq'
    rw [hm2]; exact hq q hq' hbq

/-- The end of the innermost run `f` (sec-updatereaction), if the invariant holds for its effect when it is not running any more. -/
theorem pop_inv {E A H T : Nat → Prop} {f : Fr V X} {fs : List (Fr V X)} {p : Bool} {st : TS V X R} (hst : st.stk = f :: fs) (i : Inv g.x E A H st)
    (hv : f.e ∉ fs.map (·.e) → ∀ r, st.effs f.e = some r → r.dead = false → r.k.br = false →
      (r.ran = true ∨ r.status = .dirty) ∧ (r.st = .clean → InU st f.e ∨ Seen st.d f.e r)) :
    Inv g.x E A H (popRun f fs p st) ∧ Ctx T st (popRun f fs p st) ∧ stkE (popRun f fs p st) = fs.map (·.e) := by
  have hsk := popRun_stk f fs p st
  generalize hb : popRun f fs p st = b at hsk ⊢
  have he : b.effs = st.effs := by rw [← hb]; rfl
  have hs : b.shp = st.shp := shp_congr he
  have hu : ∀ x, InU b x ↔ InU st x := fun x => by unfold InU; rw [← hb]; rfl
  have hd : b.d = st.d := by rw [← hb]; rfl
  have hss : ∀ q ∈ b.stk, ∃ q' ∈ fs, q'.sact = q.sact ∧ q'.e = q.e := by
    intro q hq; rw [← hb] at hq; unfold popRun at hq; dsimp only at hq
    cases fs with
    | nil => cases hq
    | cons f' fs' =>
      dsimp only at hq
      split at hq <;> rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact ⟨f', by simp, rfl, rfl⟩
      · exact ⟨q, by simp [hq], rfl, rfl⟩
      · subst hq; exact ⟨q, by simp, rfl, rfl⟩
      · exact ⟨q, by simp [hq], rfl, rfl⟩
  have hdp := i.vl.dp.ar
  rw [hst] at hdp
  refine ⟨⟨i.tree.of hs (by rw [← hb]; rfl) (by rw [← hb]; rfl) (by rw [← hb]; rfl) (fun x hx => ?_) (fun q hq => ?_),
    i.bat.of (by rw [← hb]; rfl) (by rw [← hb]; rfl) (by rw [← hb]; rfl) (by rw [← hb]; rfl) (by rw [← hb]; rfl) (by rw [← hb]; rfl) (ki_eq hs),
    ⟨by rw [hd]; exact i.vl.dr, fun x r hr hdd hbr hsx => ?_, ⟨by rw [he]; exact i.vl.dp.bd, ?_⟩, by rw [he, ← hb]; exact i.vl.lt⟩,
    i.cov.sameQ hs (fun x => nc_congr he) (by rw [← hb]; rfl) hu (by rw [← hb]; rfl) (by rw [← hb]; rfl) (by rw [← hb]; rfl)⟩,
    ⟨.same (by rw [← hb]; rfl), by rw [← hb]; exact id, by rw [← hb]; rfl, by rw [← hb]; exact Nat.le_refl _, by rw [← hb]; exact Nat.le_refl _, fun x s h => ⟨s, by rw [hs]; exact h, rfl, fun _ => rfl⟩,
      fun c _ _ hq => by unfold Fq; rw [he]; intro r hr hbr; rw [hu]; exact hq r hr hbr⟩, hsk⟩
  · exact (i.tree.sact f (by rw [hst]; simp)).2 x (by rw [← hb] at hx; exact hx)
  · obtain ⟨q', h1, h2, h3⟩ := hss q hq
    have := i.tree.sact q' (by rw [hst]; simp [h1])
    rw [h2, h3] at this; exact this
  · rw [he] at hr; rw [hsk] at hsx; rw [hu, hd]
    by_cases hx : x = f.e
    · subst hx; exact hv hsx r hr hdd hbr
    · refine i.vl.val x r hr hdd hbr ?_
      unfold stkE; rw [hst]
      intro h; rcases List.mem_cons.mp h with h | h
      · exact hx h
      · exact hsx h
  · rw [hs]
    have h1 : b.ar = f.sar := by rw [← hb]; rfl
    rw [h1]
    refine arOk_congr ?_ hdp.2
    rw [← hb]; unfold popRun; dsimp only
    cases fs with
    | nil => rfl
    | cons f' fs' => dsimp only; split <;> rfl

/-- The effect has a mark, or it waits in [[Unprocessed]]. -/
def Mkd' (st : TS V X R) (x : Nat) : Prop := NC st x ∨ InU st x

theorem scheduleE_stk (e : Nat) (s : St) (st : TS V X R) : (scheduleE e s st).stk = st.stk := by
  have : (ensure st).stk = st.stk := by unfold ensure; split <;> rfl
  unfold scheduleE; generalize ensure st = a at this ⊢; dsimp only; split
  · exact this
  · have h2 : (upE e (Ef.raiseTo (if decide (a.proc ≠ a.cur) && a.ar.isNone then St.maybe else s)) a).stk = a.stk := by unfold upE; split <;> rfl
    exact h2.trans this

theorem selfInv_stk (f : Fr V X) (st : TS V X R) : (selfInv f st).stk = st.stk := by
  unfold selfInv; split
  · split
    · exact scheduleE_stk ..
    · split
      · exact scheduleE_stk ..
      · rfl
  · rfl

theorem scheduleE_upv {T : Nat → Prop} (e : Nat) (s : St) {st : TS V X R} (h : Vl g.x st) (hs : s ≠ .clean)
    (hr : NonR st.shp e) (hq : Fq st e → (∀ r, st.effs e = some r → r.k.br = true) ∨ T e) :
    UpV g.x T st (scheduleE e s st) ∧ InQ (scheduleE e s st) e := by
  obtain ⟨h1, h2⟩ := scheduleE_up (T := T) e s st hs hr hq
  exact ⟨.of' h h1 (scheduleE_d ..) (scheduleE_ks ..), h2⟩

/-- Steps 7.c to 7.e of UpdateReaction (sec-updatereaction): afterwards the effect has a mark, or its dependencies are up to date. -/
theorem selfInv_inv {f : Fr V X} {st : TS V X R} {q : Ef V X} (hq : st.effs f.e = some q) (hdq : q.deps = f.acc) (h : Vl g.x st) :
    UpV g.x (· = f.e) st (selfInv f st) ∧ (Mkd' (selfInv f st) f.e ∨ CleanDeps (selfInv f st).d f.acc) ∧
      (q.st = .clean → NC (selfInv f st) f.e → InQ (selfInv f st) f.e) := by
  have hnr : f.acc ≠ [] → NonR st.shp f.e := by
    refine fun ha => ⟨_, shp_some hq, fun h2 => ?_⟩
    have h2 : q.k = .root := h2
    exact ha (hdq.symm.trans (h.dp.bd _ q hq (by rw [h2]; rfl)))
  have hcase : ∀ s, s ≠ St.clean → f.acc ≠ [] → UpV g.x (· = f.e) st (scheduleE f.e s st) ∧ (Mkd' (scheduleE f.e s st) f.e ∨ CleanDeps (scheduleE f.e s st).d f.acc) ∧
      (q.st = .clean → NC (scheduleE f.e s st) f.e → InQ (scheduleE f.e s st) f.e) := fun s hs ha => by
    obtain ⟨u, v⟩ := scheduleE_upv (T := (· = f.e)) f.e s h hs (hnr ha) (fun _ => .inr rfl)
    exact ⟨u, .inl (scheduleE_nu hs ⟨q, hq⟩), fun _ _ => v⟩
  unfold selfInv; rw [hq]; dsimp only [Option.any_some]
  split
  · rename_i hc
    have hc : q.st = .clean := by simpa using hc
    split
    · rename_i h1
      exact hcase .dirty (by simp) (fun ha => by rw [ha] at h1; simp at h1)
    · split
      · rename_i h1
        exact hcase .maybe (by simp) (fun ha => by rw [ha] at h1; simp at h1)
      · rename_i h1 h2
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false] at h1 h2
        refine ⟨.refl h, .inr (fun dp hdp => ⟨?_, (XM.freshB_iff st.d _).mp ?_⟩), fun _ hn => ?_⟩
        · simpa using h1.2 dp hdp
        · simpa using h2 dp hdp
        · obtain ⟨q', k1, k2⟩ := hn; rw [hq] at k1; cases k1; exact absurd hc k2
  · rename_i hc
    have hc : q.st ≠ .clean := by simpa using hc
    exact ⟨.refl h, .inl (.inl ⟨q, hq, hc⟩), fun h => absurd h hc⟩

/-- The end of a run that returns: the invariant holds, and an effect that ran for the first time is in a list if it has a mark. -/
theorem commit_post {f : Fr V X} {fs : List (Fr V X)} (td : Option (List (Nat × V))) {st : TS V X R} (hst : st.stk = f :: fs) (i : Inv g.x Non Non Non st) :
    Inv g.x Non Non Non (commit g td st) ∧ Ctx (· = f.e) st (commit g td st) ∧
      (Fq st f.e → ¬ Br st.shp f.e → NC (commit g td st) f.e → InQ (commit g td st) f.e) := by
  have hNC : ∀ b : TS V X R, Fq b f.e → ¬ Br b.shp f.e → NC b f.e → InQ b f.e := by
    rintro b h1 h2 ⟨r, h3, h4⟩
    cases hb : r.k.br with
    | true => exact absurd ⟨_, shp_some h3, hb⟩ h2
    | false => exact absurd (st_clean (h1 r h3 hb).1) h4
  unfold commit; rw [hst]; dsimp only
  split
  · rename_i hn
    obtain ⟨i1, c1, _⟩ := pop_inv (T := (· = f.e)) (p := true) hst i (fun _ r hr => by rw [hn] at hr; cases hr)
    exact ⟨i1, c1, fun _ _ ⟨r, h, _⟩ => by have h : st.effs f.e = some r := h; rw [hn] at h; cases h⟩
  · rename_i r hr
    split
    · rename_i hd
      obtain ⟨i1, c1, _⟩ := pop_inv (T := Non) (p := true) hst i (fun _ q hq hdq => by rw [hr] at hq; cases hq; rw [hd] at hdq; cases hdq)
      have c1' : Ctx (· = f.e) st (popRun f fs true st) := { c1 with fq := fun c _ => c1.fq c id }
      have hq1 : Fq st f.e → Fq (popRun f fs true st) f.e := id
      have hs1 : (popRun f fs true st).shp = st.shp := rfl
      split
      · rename_i ws
        have u := emit_up (.teardown f.e) (popRun f fs true st) Non
        have u1 : UpV g.x Non _ _ := .of' i1.vl u rfl ⟨rfl, rfl⟩
        have u2 := u1.trans (wrL_up (T := Non) g ws u1.vl).1
        refine ⟨u2.inv i1, c1'.trans (u2.up.weak (fun _ h => h.elim)).ctx, fun h1 h2 => ?_⟩
        exact hNC _ (u2.up.fq _ id (hq1 h1)) (by rw [u2.up.sh.shp]; exact h2)
      · exact ⟨i1, c1', fun h1 h2 => hNC _ (hq1 h1) h2⟩
    · rename_i hd
      have hd : r.dead = false := by simpa using hd
      have key := commit_inv td hst hr hd i
      dsimp only at key
      generalize weaken f (upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st) = s1 at key ⊢
      obtain ⟨i1, c1, k1, k2, k3, k4, ⟨q, q1, q2, q3, q4, q5⟩, k5⟩ := key
      obtain ⟨u, m, hq⟩ := selfInv_inv q1 q2 i1.vl
      have i2 := u.inv i1
      have hk : (selfInv f s1).stk = f :: fs := by
        rw [selfInv_stk]; exact k1.trans hst
      obtain ⟨i3, c3, _⟩ := pop_inv (T := (· = f.e)) (p := true) hk i2 (fun _ q' hq' _ _ => by
        obtain ⟨q0, m1, m2, m3, _⟩ := u.up.back hq'
        rw [q1] at m1; cases m1
        refine ⟨.inl (m3.trans q3), fun hc => ?_⟩
        exact m.imp (fun h => h.resolve_left (fun ⟨q'', n1, n2⟩ => by rw [hq'] at n1; cases n1; exact n2 hc)) (fun h => .inl (by rw [m2, q2]; exact h)))
      refine ⟨i3, (c1.trans u.up.ctx).trans c3, fun h1 h2 h3 => ?_⟩
      have h3' : NC (selfInv f s1) f.e := h3
      have hbr : r.k.br = false := by
        cases hb : r.k.br with
        | true => exact absurd ⟨_, shp_some hr, hb⟩ h2
        | false => rfl
      have hcl : q.st = .clean := by
        cases hc : q.st with
        | clean => rfl
        | _ => exact absurd (st_clean (h1 r hr hbr).1) (by obtain ⟨z, z1, z2⟩ := k5.mpr ⟨q, q1, by rw [hc]; simp⟩; rw [hr] at z1; cases z1; exact z2)
      exact hq hcl h3'

/-! ### The creation of an effect -/

/-- Steps 1 and 2 of CreateEffect (sec-createeffect). -/
theorem create_inv {A T : Nat → Prop} {par : Option Nat} {t : Nat} {st : TS V X R} (hp : ∀ p, par = some p → p < st.next) (hr : par = none → g.kind t = .root) (i : Inv g.x Non A Non st) :
    Inv g.x (· = st.next) A (· = st.next) (create g par t st) ∧ Ctx T st (create g par t st) ∧
      (∃ s, (create g par t st).shp st.next = some s ∧ s.k = g.kind t ∧ s.parent = par ∧ s.kids = [] ∧ s.dead = false) ∧
      NC (create g par t st) st.next ∧ ∀ x, ¬ Kid (create g par t st).shp st.next x := by
  generalize hb : create g par t st = b
  generalize hin : (decide (g.kind t ≠ .root) && par.any (fun p => (st.effs p).any (fun q => q.inert))) = inr
  let n : Ef V X := ⟨g.kind t, t, par, [], [], .dirty, inr, false, false, false, none, 0, none⟩
  have he : ∀ x, b.effs x = if x = st.next then some n else st.effs x := by intro x; rw [← hb]; unfold create; rw [hin]; simp only [oset]; rfl
  have hs : ∀ x, b.shp x = if x = st.next then some n.shp else st.shp x := by
    intro x; unfold TS.shp; rw [he]; split <;> rfl
  have hlt : ∀ {x s}, st.shp x = some s → x < st.next := fun {x s} h => (i.tree.lt x).mp ⟨s, h⟩
  have hs' : ∀ {x s}, st.shp x = some s → b.shp x = some s := fun {x s} h => by rw [hs, ite_eq_right (Nat.ne_of_lt (hlt h))]; exact h
  have hs2 : ∀ {x s}, b.shp x = some s → x ≠ st.next → st.shp x = some s := fun {x s} h hx => by rw [hs, ite_eq_right hx] at h; exact h
  have hbn : b.next = st.next + 1 := by rw [← hb]; rfl
  have r1 : b.sched = st.sched := by rw [← hb]; rfl
  have r2 : b.unproc = st.unproc := by rw [← hb]; rfl
  have r3 : b.frames = st.frames := by rw [← hb]; rfl
  have r4 : b.fresh = st.fresh := by rw [← hb]; rfl
  have r5 : b.nfl = st.nfl := by rw [← hb]; rfl
  have r6 : b.stk = st.stk := by rw [← hb]; rfl
  have r7 : b.d = st.d := by rw [← hb]; rfl
  have hopen : ∀ {x}, Open b.shp x → x < st.next → Open st.shp x := by
    intro x o
    induction o with
    | root h1 h2 h3 => exact fun hx => .root (hs2 h1 (Nat.ne_of_lt hx)) h2 h3
    | sub h1 h2 h3 h4 h5 _ ih =>
      intro hx
      have h1' := hs2 h1 (Nat.ne_of_lt hx)
      exact .sub h1' h2 h3 h4 h5 (ih (Nat.lt_trans (i.tree.par h1' h5) hx))
  have hkid : ∀ {p x}, Kid st.shp p x → Kid b.shp p x := fun {p x} ⟨⟨s, h1, h2⟩, q, h3, h4⟩ => ⟨⟨s, hs' h1, h2⟩, q, hs' h3, h4⟩
  have hnk : ∀ x, ¬ Kid b.shp st.next x := by
    rintro x ⟨_, q, h3, h4⟩; rw [hs, ite_eq_left rfl] at h3; cases h3; cases h4
  have hbel : ∀ {c x}, Below st.shp c x → Below b.shp c x := by
    intro c x h; induction h with
    | refl => exact .refl
    | sub h1 h2 h3 _ ih => exact .sub (hs' h1) h2 h3 ih
  have hnc : ∀ x, x < st.next → (NC b x ↔ NC st x) := fun x hx => by unfold NC; rw [he, ite_eq_right (Nat.ne_of_lt hx)]
  have hnc' : ∀ {x}, NC st x → x < st.next := fun {x} ⟨r, h, _⟩ => i.vl.lt x r h
  have hbr : ∀ {x}, x < st.next → (Br b.shp x ↔ Br st.shp x) := fun {x} hx => by unfold Br; rw [hs, ite_eq_right (Nat.ne_of_lt hx)]
  refine ⟨⟨⟨fun x => ?_, fun {x s p} h1 h2 => ?_, fun {x s} h1 h2 => ?_, fun {p q x} h1 h2 => ?_, fun {x s p} h1 h2 h3 h4 => ?_, fun {x s} h1 h2 => ?_, fun q hq => ?_, fun x hx => ?_, fun f hf => ?_⟩,
      i.bat.of (by rw [← hb]; rfl) r1 r2 (by rw [← hb]; rfl) r3 (by rw [← hb]; rfl) (fun _ s h => ⟨s, hs' h, rfl⟩), ⟨by rw [r7]; exact i.vl.dr, fun x r hr' hd hbr' hsx => ?_, ⟨fun x r hr' hbr' => ?_, ?_⟩, fun x r hr' => ?_⟩, ?_⟩,
    ⟨.same r3, by rw [← hb]; exact id, r4, Nat.le_of_eq r5.symm, by rw [hbn]; exact Nat.le_succ _, fun x s h => ⟨s, hs' h, rfl, fun _ => rfl⟩, fun c _ hc hq r hr' => ?_⟩,
    ⟨n.shp, by rw [hs, ite_eq_left rfl], rfl, rfl, rfl, rfl⟩, ⟨n, by rw [he, ite_eq_left rfl], by simp [n]⟩, hnk⟩
  · rw [hs, hbn]; split
    · rename_i h; subst h; exact ⟨fun _ => Nat.lt_succ_self _, fun _ => ⟨_, rfl⟩⟩
    · rename_i h; rw [i.tree.lt]; omega
  · rw [hs] at h1; split at h1
    · rename_i h; subst h; cases h1; exact hp p h2
    · exact i.tree.par h1 h2
  · rw [hs] at h1; split at h1
    · cases h1
      cases hpar : par with
      | none => exact absurd (hr hpar) h2
      | some p => exact ⟨p, hpar⟩
    · exact i.tree.top h1 h2
  · rw [hs] at h1; split at h1
    · cases h1; cases h2
    · obtain ⟨s, k1, k2⟩ := i.tree.kid h1 h2; exact ⟨s, hs' k1, k2⟩
  · rw [hs] at h1; split at h1
    · rename_i h; exact .inr (.inr h)
    · rcases i.tree.att h1 h2 h3 h4 with k | k | k
      · exact .inl (hkid k)
      · exact .inr (.inl (by rw [r4]; exact k))
      · exact k.elim
  · rw [hs] at h1; split at h1
    · cases h1; cases h2
    · exact i.tree.own h1 h2
  · rw [r4] at hq; rw [r5]
    obtain ⟨k1, ⟨s, k2, k3⟩, k4⟩ := i.tree.frs q hq
    refine ⟨k1, ⟨s, hs' k2, k3⟩, fun p s' h => ?_⟩
    rw [hs] at h; split at h
    · cases h; simp [n, Ef.shp]
    · exact k4 p s' h
  · rw [hbn]; exact Nat.lt_succ_of_lt (i.tree.act x (by rw [← hb] at hx; exact hx))
  · rw [hbn]; have := i.tree.sact f (by rw [← r6]; exact hf); exact ⟨Nat.lt_succ_of_lt this.1, fun x hx => Nat.lt_succ_of_lt (this.2 x hx)⟩
  · rw [he] at hr'; split at hr'
    · cases hr'; exact ⟨.inr (status_nc (by simp [n])), fun h => by cases h⟩
    · unfold InU; rw [r2, r7]; exact i.vl.val x r hr' hd hbr' (by unfold stkE at *; rw [← r6]; exact hsx)
  · rw [he] at hr'; split at hr'
    · cases hr'; rfl
    · exact i.vl.dp.bd x r hr' hbr'
  · -- the runs in progress are runs of effects that exist
    have har : b.ar = st.ar := by rw [← hb]; rfl
    rw [har, r6]
    exact arOk_mem (fun f hf => (hbr (i.tree.sact f hf).1).mp) i.vl.dp.ar
  · rw [hbn]; rw [he] at hr'; split at hr'
    · rename_i h; subst h; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (i.vl.lt x r hr')
  · intro x hx o hnx
    have hxl : x < st.next := by
      obtain ⟨r, h1, _⟩ := hnx
      rw [he, ite_eq_right hx] at h1; exact i.vl.lt x r h1
    have hq : ∀ {y}, InQ st y → InQ b y := fun {y} h => by unfold InQ InU at *; rw [r1, r2]; exact h
    refine (i.cov x id (hopen o hxl) ((hnc x hxl).mp hnx)).imp (fun h => ?_) (fun ⟨k1, k2⟩ => ⟨fun h => k1 ((hbr hxl).mp h), k2.imp hq (by rw [r3]; exact id)⟩)
    refine h.lift (b := b) (Q := Due A b) (fun y oy hb' => ?_) (fun p y oy hky _ k1 k2 => ?_) o
    · rcases hb' with k | ⟨q, k1, k2, k3⟩ | k | ⟨f, k1, q, k2, k3, k4⟩ | ⟨⟨s, k1, k0⟩, k2, k3⟩
      · exact .base (.inl k)
      · exact .base (.inr (.inl ⟨q, by rw [r4]; exact k1, by rw [r5]; exact k2, hbel k3⟩))
      · exact .base (.inr (.inr (.inl (by rw [r3]; exact k))))
      · exact .base (.inr (.inr (.inr (.inl ⟨f, by rw [r3]; exact k1, q, k2, hkid k3, k4⟩))))
      · exact .base (.inr (.inr (.inr (.inr ⟨⟨s, hs' k1, k0⟩, (hnc y (hnc' k2)).mpr k2, hq k3⟩))))
    · have hpl : p < st.next := by obtain ⟨_, q, h3, _⟩ := hky; exact hlt h3
      exact .down (hkid hky) (k2 (oy.kid (hkid hky))) (fun h => (hnc p hpl).mpr (k1 ((hbr hpl).mp h)))
  · have hcl : c < st.next := by
      obtain ⟨q, h1, h2⟩ := hc; obtain ⟨_, ⟨s, h3, _⟩, _⟩ := i.tree.frs q h1; exact h2 ▸ hlt h3
    rw [he, ite_eq_right (Nat.ne_of_lt hcl)] at hr'
    unfold InU; rw [r2]; exact hq r hr'

end

end SvelteReactivity.Pkg07Reactivity13
