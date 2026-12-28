/-
  Annex D.1, package 07-reactivity-13: the invariant of the machine, and the operations that change the effect tree.

  `Inv g E A H st` has the tree (`Tree`), the lists of the batch (`Bat`), the marks (`Vl`: no lost update) and the coverage (`Cov`).
  `E` and `A` are effects that DestroyEffectChildren is about to destroy; `H` is the effect that RunEffect is about to run.

  Clause references: sec-destroyeffect, sec-destroyeffectchildren, sec-runteardown, sec-pauseeffect, sec-resumeeffect,
  sec-isdirty, sec-updatereaction.
-/
import SvelteReactivity.Pkg07Reactivity13Cover

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)

variable {V X R : Type}

theorem Cov.weak {A A' H H' : Nat → Prop} {st : TS V X R} (c : Cov A H st) (ha : ∀ x, Open st.shp x → A x → A' x)
    (hh : ∀ x, Open st.shp x → NC st x → H x → H' x) : Cov A' H' st := by
  intro x hx o hn
  refine (c x (fun h => hx (hh x o hn h)) o hn).imp (fun h => ?_) id
  exact h.mono rfl (fun _ _ h => h) (fun y oy hb => .base (hb.imp (ha y oy) id)) o

theorem Tree.weak {E E' : Nat → Prop} {st : TS V X R} (t : Tree E st) (h : ∀ x s, st.shp x = some s → s.dead = false → s.k ≠ .root → E x → E' x) : Tree E' st :=
  ⟨t.lt, t.par, t.top, t.kid, fun h1 h2 h3 h4 => (t.att h1 h2 h3 h4).imp id (Or.imp id (h _ _ h1 h2 h3)), t.own, t.frs, t.act, t.sact⟩

structure Inv [Inhabited V] [DecidableEq V] [Keep V X] (g : XGraph V X R) (E A H : Nat → Prop) (st : TS V X R) : Prop where
  tree : Tree E st
  bat : Bat st
  vl : Vl g st
  cov : Cov A H st

section
variable [Inhabited V] [DecidableEq V] [Keep V X] {g : G V X R}

theorem Inv.weak {E E' A A' H H' : Nat → Prop} {st : TS V X R} (i : Inv g.x E A H st)
    (he : ∀ x s, st.shp x = some s → s.dead = false → s.k ≠ .root → E x → E' x) (ha : ∀ x, Open st.shp x → A x → A' x)
    (hh : ∀ x, Open st.shp x → NC st x → H x → H' x) : Inv g.x E' A' H' st :=
  ⟨i.tree.weak he, i.bat, i.vl, i.cov.weak ha hh⟩

theorem UpV.inv {T E A H : Nat → Prop} {a b : TS V X R} (u : UpV g.x T a b) (i : Inv g.x E A H a) : Inv g.x E A H b :=
  ⟨u.up.sh.tree i.tree, u.up.bat i.bat, u.vl, u.up.cov i.cov⟩

/-- What the operations keep of the effects whose first run is in progress, of the ProcessBatch operations and of FlushCount. -/
structure Ctx (T : Nat → Prop) (a b : TS V X R) : Prop where
  fx : Fx a b
  coll : a.coll = false → b.coll = false
  fresh : b.fresh = a.fresh
  nfl : a.nfl ≤ b.nfl
  next : a.next ≤ b.next
  ki : ∀ x s, a.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k ∧ (s.k ≠ .root → s'.parent = s.parent)
  fq : ∀ c, ¬ T c → (∃ q ∈ a.fresh, q.1 = c) → Fq a c → Fq b c

theorem Ctx.refl (T : Nat → Prop) (a : TS V X R) : Ctx T a a := ⟨.refl a, id, rfl, Nat.le_refl _, Nat.le_refl _, fun _ s h => ⟨s, h, rfl, fun _ => rfl⟩, fun _ _ _ h => h⟩

theorem Ctx.trans {T : Nat → Prop} {a b c : TS V X R} (h : Ctx T a b) (k : Ctx T b c) : Ctx T a c :=
  ⟨h.fx.trans h.coll k.fx, k.coll ∘ h.coll, k.fresh.trans h.fresh, Nat.le_trans h.nfl k.nfl, Nat.le_trans h.next k.next,
    fun x s hs => let ⟨_, h1, h2, h5⟩ := h.ki x s hs; let ⟨s2, h3, h4, h6⟩ := k.ki x _ h1
      ⟨s2, h3, h4.trans h2, fun hk => (h6 (fun h => hk (h2.symm.trans h))).trans (h5 hk)⟩,
    fun c hc hf hq => k.fq c hc (by rw [h.fresh]; exact hf) (h.fq c hc hf hq)⟩

theorem Up.ctx {T : Nat → Prop} {a b : TS V X R} (u : Up T a b) : Ctx T a b :=
  ⟨u.fx, fun h => u.coll.trans h, u.sh.fresh, Nat.le_of_eq u.sh.nfl.symm, Nat.le_of_eq u.sh.next.symm,
    fun x s hs => ⟨s, by rw [u.sh.shp]; exact hs, rfl, fun _ => rfl⟩, fun c hc _ => u.fq c hc⟩

/-! ### Operations that take effects out of the tree -/

/-- Same effects with the same kind, marks, edges and pauses; [[Parent]] changes for root effects only, [[Children]] freely; an
  effect can be destroyed. -/
structure Sp (a b : TS V X R) : Prop where
  rec' : ∀ x r, a.effs x = some r → ∃ r', b.effs x = some r' ∧ r'.k = r.k ∧ (r.k ≠ .root → r'.parent = r.parent) ∧ (r.inert = true → r'.inert = true) ∧
    ((r.own = true → r.inert = true) → r'.own = true → r'.inert = true) ∧ (r.dead = true → r'.dead = true) ∧ (r'.st = r.st ∧ r'.left = r.left) ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ (∀ p, r'.parent = some p → r.parent = some p)
  none : ∀ x, a.effs x = none → b.effs x = none
  d : b.d = a.d
  next : b.next = a.next
  sched : b.sched = a.sched
  unproc : b.unproc = a.unproc
  frames : b.frames = a.frames
  coll : b.coll = a.coll
  fresh : b.fresh = a.fresh
  nfl : b.nfl = a.nfl
  stk : b.stk = a.stk
  act : b.act = a.act
  ar : b.ar = a.ar
  cur : b.cur = a.cur
  view : b.view = a.view
  bn : b.bn = a.bn

theorem Sp.back {a b : TS V X R} (h : Sp a b) {x : Nat} {r' : Ef V X} (hr : b.effs x = some r') : ∃ r, a.effs x = some r ∧
    r'.k = r.k ∧ (r.k ≠ .root → r'.parent = r.parent) ∧ (r.inert = true → r'.inert = true) ∧
    ((r.own = true → r.inert = true) → r'.own = true → r'.inert = true) ∧ (r.dead = true → r'.dead = true) ∧ (r'.st = r.st ∧ r'.left = r.left) ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ (∀ p, r'.parent = some p → r.parent = some p) := by
  cases hx : a.effs x with
  | none => rw [h.none x hx] at hr; cases hr
  | some r => obtain ⟨q, h1, h2⟩ := h.rec' x r hx; rw [hr] at h1; cases h1; exact ⟨r, rfl, h2⟩

theorem Sp.open' {a b : TS V X R} (h : Sp a b) {x : Nat} (o : Open b.shp x) : Open a.shp x := by
  induction o with
  | root h1 h2 h3 =>
    obtain ⟨r', k1, rfl⟩ := shp_inv h1
    obtain ⟨r, m1, m2, _, _, _, m6, _⟩ := h.back k1
    exact .root (shp_some m1) (live_of m6 h2) (m2.symm.trans h3)
  | sub h1 h2 h3 h4 h5 _ ih =>
    obtain ⟨r', k1, rfl⟩ := shp_inv h1
    obtain ⟨r, m1, m2, m3, m4, _, m6, _⟩ := h.back k1
    have hk : r.k ≠ .root := fun hk => h3 (m2.trans hk)
    exact .sub (shp_some m1) (live_of m6 h2) hk (live_of m4 h4) ((m3 hk).symm.trans h5) ih

theorem Sp.br {a b : TS V X R} (h : Sp a b) {x : Nat} : Br b.shp x ↔ Br a.shp x := by
  constructor
  · rintro ⟨s, h1, h2⟩
    obtain ⟨r', k1, rfl⟩ := shp_inv h1
    obtain ⟨r, m1, m2, _⟩ := h.back k1
    exact ⟨_, shp_some m1, by have h2 : r'.k.br = true := h2; rw [m2] at h2; exact h2⟩
  · rintro ⟨s, h1, h2⟩
    obtain ⟨r, k1, rfl⟩ := shp_inv h1
    obtain ⟨r', m1, m2, _⟩ := h.rec' x r k1
    exact ⟨_, shp_some m1, by show r'.k.br = true; rw [m2]; exact h2⟩

theorem Sp.nc {a b : TS V X R} (h : Sp a b) {x : Nat} : NC b x ↔ NC a x := by
  constructor
  · rintro ⟨r', h1, h2⟩
    obtain ⟨r, m1, _, _, _, _, _, m7, _⟩ := h.back h1
    exact ⟨r, m1, by rw [← m7.1]; exact h2⟩
  · rintro ⟨r, h1, h2⟩
    obtain ⟨r', m1, _, _, _, _, _, m7, _⟩ := h.rec' x r h1
    exact ⟨r', m1, by rw [m7.1]; exact h2⟩

theorem Sp.below {a b : TS V X R} (h : Sp a b) {c x : Nat} (k : Below a.shp c x) : Below b.shp c x := by
  induction k with
  | refl => exact .refl
  | sub h1 h2 h3 _ ih =>
    obtain ⟨r, k1, rfl⟩ := shp_inv h1
    obtain ⟨r', m1, m2, m3, _⟩ := h.rec' _ r k1
    exact .sub (shp_some m1) (fun hk => h2 (m2.symm.trans hk)) ((m3 h2).trans h3) ih

theorem Sp.ex {a b : TS V X R} (h : Sp a b) {x : Nat} (k : Ex a x) : Ex b x := by
  obtain ⟨q, h1, h2, h3⟩ := k
  exact ⟨q, by rw [h.fresh]; exact h1, by rw [h.nfl]; exact h2, h.below h3⟩

theorem Sp.que {a b : TS V X R} (h : Sp a b) {x : Nat} : Que b x ↔ Que a x := by
  unfold Que InQ InU; rw [h.sched, h.unproc, h.frames]

theorem arOk_br {σ τ : Nat → Option Shp} (h : ∀ x, Br τ x → Br σ x) : ∀ {l : List (Fr V X)} {a : Option Nat}, ArOk σ a l → ArOk τ a l
  | [], _, _ => trivial
  | _ :: _, _, k => ⟨fun hb => k.1 (h _ hb), arOk_br h k.2⟩

theorem Sp.vl {a b : TS V X R} (h : Sp a b) (v : Vl g.x a) : Vl g.x b := by
  refine ⟨by rw [h.d]; exact v.dr, fun x r' hr hd hb hs => ?_, ⟨fun x r' hr hb => ?_, ?_⟩, fun x r' hr => ?_⟩
  · obtain ⟨r, m1, m2, _, _, _, m6, m7, m8, m9, _⟩ := h.back hr
    have hs' : x ∉ stkE a := by unfold stkE at *; rw [← h.stk]; exact hs
    have := v.val x r m1 (live_of m6 hd) (m2 ▸ hb) hs'
    unfold InU Seen Ef.status at *
    rw [m2, m7.1, m7.2, m8, m9, h.unproc, h.d]; exact this
  · obtain ⟨r, m1, m2, _, _, _, _, _, m8, _⟩ := h.back hr
    rw [m8]; exact v.dp.bd x r m1 (m2 ▸ hb)
  · rw [h.ar, h.stk]; exact arOk_br (fun x => h.br.mp) v.dp.ar
  · obtain ⟨r, m1, _⟩ := h.back hr
    rw [h.next]; exact v.lt x r m1

theorem Sp.bat {a b : TS V X R} (h : Sp a b) (u : Bat a) : Bat b := by
  obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := u
  have hk : ∀ x s, a.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k := fun x s hs => by
    obtain ⟨r, k1, rfl⟩ := shp_inv hs
    obtain ⟨r', m1, m2, _⟩ := h.rec' x r k1
    exact ⟨_, shp_some m1, m2⟩
  have hn : ∀ x, NonR a.shp x → NonR b.shp x := fun x ⟨s, h1, h2⟩ => let ⟨s', h3, h4⟩ := hk x s h1; ⟨s', h3, by rw [h4]; exact h2⟩
  have ht : ∀ x, Rt a.shp x → Rt b.shp x := fun x ⟨s, h1, h2⟩ => let ⟨s', h3, h4⟩ := hk x s h1; ⟨s', h3, by rw [h4]; exact h2⟩
  constructor
  · rw [h.cur, h.sched, h.unproc]; exact u1
  · rw [h.cur, h.view, h.unproc]; exact u2
  · rw [h.frames, h.cur, h.view]; exact u3
  · rw [h.frames, h.bn]; exact u4
  · rw [h.cur, h.bn]; exact u6
  · rw [h.unproc]; exact fun x s hx => ⟨(u7 x s hx).1, hn x (u7 x s hx).2⟩
  · rw [h.frames]; exact fun f hf => ⟨fun x hx => hn x ((u8 f hf).1 x hx), fun x hx => ht x ((u8 f hf).2 x hx)⟩

theorem Sp.fq {a b : TS V X R} (h : Sp a b) {c : Nat} (k : Fq a c) : Fq b c := by
  intro r' hr hb
  obtain ⟨r, m1, m2, _, _, _, _, m7, m8, _⟩ := h.back hr
  unfold InU Ef.status; rw [m2, m7.1, m7.2, m8, h.unproc]; exact k r m1 (m2 ▸ hb)

theorem Sp.ctx {T : Nat → Prop} {a b : TS V X R} (h : Sp a b) : Ctx T a b :=
  ⟨.same h.frames, fun k => h.coll.trans k, h.fresh, Nat.le_of_eq h.nfl.symm, Nat.le_of_eq h.next.symm,
    fun x s hs => by
      obtain ⟨r, k1, rfl⟩ := shp_inv hs
      obtain ⟨r', m1, m2, m3, _⟩ := h.rec' x r k1
      exact ⟨_, shp_some m1, m2, m3⟩, fun _ _ _ => h.fq⟩

theorem Sp.trans {a b c : TS V X R} (h : Sp a b) (k : Sp b c) : Sp a c := by
  refine ⟨fun x r hr => ?_, fun x hx => k.none x (h.none x hx), k.d.trans h.d, k.next.trans h.next, k.sched.trans h.sched, k.unproc.trans h.unproc,
    k.frames.trans h.frames, k.coll.trans h.coll, k.fresh.trans h.fresh, k.nfl.trans h.nfl, k.stk.trans h.stk, k.act.trans h.act, k.ar.trans h.ar,
    k.cur.trans h.cur, k.view.trans h.view, k.bn.trans h.bn⟩
  obtain ⟨r1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h.rec' x r hr
  obtain ⟨r2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := k.rec' x r1 a1
  exact ⟨r2, b1, b2.trans a2, fun hk => (b3 (fun h => hk (a2.symm.trans h))).trans (a3 hk), b4 ∘ a4, b5 ∘ a5, b6 ∘ a6, ⟨b7.1.trans a7.1, b7.2.trans a7.2⟩, b8.trans a8, b9.trans a9,
    fun p hp => a10 p (b10 p hp)⟩

theorem Sp.cov {A A' H : Nat → Prop} {a b : TS V X R} (h : Sp a b) (c : Cov A H a)
    (hkd : ∀ p y, Open b.shp y → Kid a.shp p y → Kid b.shp p y ∨ A' y) (ha : ∀ x, A x → A' x) : Cov A' H b := by
  intro x hx o hn
  rcases c x hx (h.open' o) (h.nc.mp hn) with hd | ⟨h1, h2⟩
  · refine .inl (hd.lift (b := b) (Q := Due A' b) (fun y oy hb => ?_) (fun p y oy hky _ h1 h2 => ?_) o)
    · rcases hb with hb | hb | hb | ⟨f, hf, q, hq, k1, k2⟩ | ⟨⟨s, k1, k2⟩, k3, k4⟩
      · exact .base (.inl (ha y hb))
      · exact .base (.inr (.inl (h.ex hb)))
      · exact .base (.inr (.inr (.inl (by rw [h.frames]; exact hb))))
      · rcases hkd _ y oy k1 with k | k
        · exact .base (.inr (.inr (.inr (.inl ⟨f, by rw [h.frames]; exact hf, q, hq, k, k2⟩))))
        · exact .base (.inl k)
      · obtain ⟨r, k5, rfl⟩ := shp_inv k1
        obtain ⟨r', n1, n2, _⟩ := h.rec' y r k5
        exact .base (.inr (.inr (.inr (.inr ⟨⟨_, shp_some n1, n2.trans k2⟩, h.nc.mpr k3, by unfold InQ InU at *; rw [h.sched, h.unproc]; exact k4⟩))))
    · rcases hkd p y oy hky with k | k
      · exact .down k (h2 (oy.kid k)) (fun hb => h.nc.mpr (h1 (h.br.mp hb)))
      · exact .base (.inl k)
  · exact .inr ⟨fun hb => h1 (h.br.mp hb), h.que.mpr h2⟩

/-- An operation that removes effects from [[Children]] or destroys them: an effect that is not destroyed and that has lost its
  place in the tree is in `E'` and `A'`. -/
theorem Sp.inv {E A E' A' H : Nat → Prop} {a b : TS V X R} (h : Sp a b) (i : Inv g.x E A H a)
    (hkids : ∀ p q', b.shp p = some q' → ∃ q, a.shp p = some q ∧ ∀ x ∈ q'.kids, x ∈ q.kids)
    (hk : ∀ p x s, Kid a.shp p x → b.shp x = some s → s.dead = false → Kid b.shp p x ∨ (E' x ∧ A' x))
    (he : ∀ x, E x → E' x) (ha : ∀ x, A x → A' x) : Inv g.x E' A' H b := by
  have hns : ∀ x s, b.shp x = some s → ∃ s0, a.shp x = some s0 ∧ s.k = s0.k ∧ (s0.k ≠ .root → s.parent = s0.parent) ∧ (s0.inert = true → s.inert = true) ∧ ((s0.own = true → s0.inert = true) → s.own = true → s.inert = true) ∧
      (s0.dead = true → s.dead = true) ∧ ∀ p, s.parent = some p → s0.parent = some p := by
    intro x s hs
    obtain ⟨r', k1, rfl⟩ := shp_inv hs
    obtain ⟨r, m1, m2, m3, m4, m5, m6, _, _, _, m10⟩ := h.back k1
    exact ⟨_, shp_some m1, m2, m3, m4, m5, m6, m10⟩
  have hns' : ∀ x s0, a.shp x = some s0 → ∃ s, b.shp x = some s ∧ s.k = s0.k ∧ (s0.k ≠ .root → s.parent = s0.parent) := by
    intro x s hs
    obtain ⟨r, k1, rfl⟩ := shp_inv hs
    obtain ⟨r', m1, m2, m3, _⟩ := h.rec' x r k1
    exact ⟨_, shp_some m1, m2, m3⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := i.tree
  refine ⟨⟨fun x => ?_, fun {x s p} h1 h2 => ?_, fun {x s} h1 h2 => ?_, fun {p q x} h1 h2 => ?_, fun {x s p} h1 h2 h3 h4 => ?_, fun {x s} h1 h2 => ?_, fun q hq => ?_, ?_, ?_⟩, h.bat i.bat, h.vl i.vl, ?_⟩
  · rw [h.next, ← t1]
    exact ⟨fun ⟨s, hs⟩ => let ⟨s0, h0, _⟩ := hns x s hs; ⟨s0, h0⟩, fun ⟨s, hs⟩ => let ⟨s0, h0, _⟩ := hns' x s hs; ⟨s0, h0⟩⟩
  · obtain ⟨s0, k1, _, _, _, _, _, k7⟩ := hns x s h1; exact t2 k1 (k7 p h2)
  · obtain ⟨s0, k1, k2, k3, _⟩ := hns x s h1
    have hk0 : s0.k ≠ .root := fun hk => h2 (k2.trans hk)
    rw [k3 hk0]; exact t3 k1 hk0
  · obtain ⟨q0, k1, k2⟩ := hkids p q h1
    obtain ⟨s0, m1, m2⟩ := t4 k1 (k2 x h2)
    obtain ⟨s, n1, n2, n3⟩ := hns' x s0 m1
    refine ⟨s, n1, fun hk => ?_⟩
    have hk0 : s0.k ≠ .root := fun h => hk (n2.trans h)
    rw [n3 hk0]; exact m2 hk0
  · obtain ⟨s0, k1, k2, k3, _, _, k6, _⟩ := hns x s h1
    have hk0 : s0.k ≠ .root := fun hk => h3 (k2.trans hk)
    rcases t5 k1 (live_of k6 h2) hk0 ((k3 hk0).symm.trans h4) with m | m | m
    · exact (hk p x s m h1 h2).imp id (fun k => .inr k.1)
    · exact .inr (.inl (by rw [h.fresh]; exact m))
    · exact .inr (.inr (he x m))
  · obtain ⟨s0, k1, _, _, k4, k5, _⟩ := hns x s h1
    exact k5 (t6 k1) h2
  · rw [h.fresh] at hq; rw [h.nfl]
    obtain ⟨m1, ⟨s0, m2, m3, m4⟩, m5⟩ := t7 q hq
    obtain ⟨s, n1, n2, _⟩ := hns' _ s0 m2
    refine ⟨m1, ⟨s, n1, by rw [n2]; exact m3, by rw [n2]; exact m4⟩, fun p s' hs' hm => ?_⟩
    obtain ⟨q0, k1, k2⟩ := hkids p s' hs'
    exact m5 p q0 k1 (k2 _ hm)
  · rw [h.act, h.next]; exact t8
  · rw [h.stk, h.next]; exact t9
  · exact h.cov i.cov (fun p y oy hy => by obtain ⟨s, m1, m2⟩ := oy.live; exact (hk p y s hy m1 m2).imp id (·.2)) ha

/-- `upE` with a function that changes at most [[Children]], [[Parent]] of a root effect and [[Destroyed]]. -/
theorem upE_sp {e : Nat} {f : Ef V X → Ef V X} (st : TS V X R)
    (h : ∀ r, st.effs e = some r → (f r).k = r.k ∧ (r.k ≠ .root → (f r).parent = r.parent) ∧ (r.inert = true → (f r).inert = true) ∧
    ((r.own = true → r.inert = true) → (f r).own = true → (f r).inert = true) ∧ (r.dead = true → (f r).dead = true) ∧ ((f r).st = r.st ∧ (f r).left = r.left) ∧ (f r).deps = r.deps ∧ (f r).ran = r.ran ∧ (∀ p, (f r).parent = some p → r.parent = some p)) :
    Sp st (upE e f st) := by
  constructor
  · intro x r hr
    rw [upE_eff]; split
    · rename_i hx; subst hx; rw [hr]; exact ⟨f r, rfl, h r hr⟩
    · exact ⟨r, hr, rfl, fun _ => rfl, id, id, id, ⟨rfl, rfl⟩, rfl, rfl, fun _ h => h⟩
  · intro x hx; rw [upE_eff]; split
    · rename_i he; subst he; rw [hx]; rfl
    · exact hx
  all_goals unfold upE; split <;> rfl

theorem upE_kids_sp (e : Nat) (F : List Nat → List Nat) (st : TS V X R) : Sp st (upE e (fun r => { r with kids := F r.kids }) st) :=
  upE_sp st (fun _ _ => ⟨rfl, fun _ => rfl, id, id, id, ⟨rfl, rfl⟩, rfl, rfl, fun _ h => h⟩)

theorem upE_shp' (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) (x : Nat) :
    (upE e f st).shp x = if x = e then (st.effs e).map (fun r => (f r).shp) else st.shp x := by
  unfold TS.shp; rw [upE_eff]; split
  · rw [Option.map_map]; rfl
  · rfl

/-- Taking the effects `cs` out of the children of `e`. -/
theorem cut_inv {E A H : Nat → Prop} {e : Nat} {st : TS V X R} (cs : List Nat) (F : List Nat → List Nat) (hF : ∀ l x, x ∈ F l → x ∈ l)
    (hc : ∀ r, st.effs e = some r → ∀ x ∈ r.kids, x ∉ F r.kids → x ∈ cs) (i : Inv g.x E A H st) :
    Inv g.x (fun x => E x ∨ (x ∈ cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root)) (fun x => A x ∨ (x ∈ cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root)) H
      (upE e (fun r => { r with kids := F r.kids }) st) := by
  refine (upE_kids_sp e F st).inv i (fun p q' hq => ?_) (fun p x s hk _ _ => ?_) (fun _ => .inl) (fun _ => .inl)
  · rw [upE_shp'] at hq; split at hq
    · rename_i h; subst h
      cases hr : st.effs p with
      | none => rw [hr] at hq; cases hq
      | some r => rw [hr] at hq; cases hq; exact ⟨_, shp_some hr, fun x hx => hF _ x hx⟩
    · exact ⟨q', hq, fun _ h => h⟩
  · obtain ⟨⟨s0, h1, h2, h3⟩, q, h4, h5⟩ := hk
    have hx : ∃ s, (upE e (fun r => { r with kids := F r.kids }) st).shp x = some s ∧ s.k ≠ .root ∧ s.parent = some p := by
      rw [upE_shp']; split
      · rename_i h; subst h
        obtain ⟨r, k1, rfl⟩ := shp_inv h1
        rw [k1]; exact ⟨_, rfl, h2, h3⟩
      · exact ⟨s0, h1, h2, h3⟩
    by_cases hp : p = e
    · subst hp
      obtain ⟨r, k1, rfl⟩ := shp_inv h4
      by_cases hm : x ∈ F r.kids
      · exact .inl ⟨hx, { r with kids := F r.kids }.shp, by rw [upE_shp', ite_eq_left rfl, k1]; rfl, hm⟩
      · have : x ∈ cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root := ⟨hc r k1 x h5 hm, s0, h1, h2⟩
        exact .inr ⟨.inr this, .inr this⟩
    · exact .inl ⟨hx, q, by rw [upE_shp', ite_eq_right hp]; exact h4, h5⟩

/-- Step 2.b of DestroyEffectChildren (sec-destroyeffectchildren). -/
theorem detach_inv {E A H : Nat → Prop} {c : Nat} {st : TS V X R} (hr : ∀ r, st.effs c = some r → r.k = .root) (i : Inv g.x E A H st) :
    Inv g.x E A H (detach c st) ∧ Sp st (detach c st) := by
  have sp : Sp st (detach c st) := upE_sp st (fun r h => ⟨rfl, fun k => absurd (hr r h) k, id, id, id, ⟨rfl, rfl⟩, rfl, rfl, fun _ h => by cases h⟩)
  refine ⟨sp.inv i (fun p q' hq => ?_) (fun p x s hk _ _ => .inl ?_) (fun _ => id) (fun _ => id), sp⟩
  · unfold detach at hq; rw [upE_shp'] at hq; split at hq
    · rename_i h; subst h
      cases hr : st.effs p with
      | none => rw [hr] at hq; cases hq
      | some r => rw [hr] at hq; cases hq; exact ⟨_, shp_some hr, fun x hx => hx⟩
    · exact ⟨q', hq, fun _ h => h⟩
  · obtain ⟨⟨s0, h1, h2, h3⟩, q, h4, h5⟩ := hk
    obtain ⟨r, k1, rfl⟩ := shp_inv h1
    have hx : x ≠ c := fun h => h2 (hr r (h ▸ k1))
    refine ⟨⟨_, by unfold detach; rw [upE_shp', ite_eq_right hx]; exact h1, h2, h3⟩, ?_⟩
    unfold detach; rw [upE_shp']; split
    · rename_i h; subst h
      obtain ⟨r, k1, rfl⟩ := shp_inv h4
      rw [k1]; exact ⟨_, rfl, h5⟩
    · exact ⟨q, h4, h5⟩

theorem emit_up (y : Ev V) (st : TS V X R) (T : Nat → Prop) : Up T st (emit y st) := by apply up_q <;> rfl

/-- Step 6 of DestroyEffect (sec-destroyeffect). -/
theorem markDead_inv {E A H : Nat → Prop} {T : Nat → Prop} {e : Nat} {st : TS V X R} (i : Inv g.x E A H st) :
    Inv g.x E A H (markDead e st) ∧ Ctx T st (markDead e st) := by
  unfold markDead; split
  · rename_i r hr
    split
    · exact ⟨i, .refl _ _⟩
    · dsimp only
      have key : ∀ s : TS V X R, Sp st s → (∀ p q', s.shp p = some q' → ∃ q, st.shp p = some q ∧ ∀ x ∈ q'.kids, x ∈ q.kids) →
          (∀ p x, x ≠ e → Kid st.shp p x → Kid s.shp p x) →
          Inv g.x E A H (emit (.destroy e) (upE e (fun r => { r with dead := true }) s)) ∧ Ctx T st (emit (.destroy e) (upE e (fun r => { r with dead := true }) s)) := by
        intro s sp h1 h2
        have sp2 : Sp s (upE e (fun r => { r with dead := true }) s) := upE_sp s (fun _ _ => ⟨rfl, fun _ => rfl, id, id, fun _ => rfl, ⟨rfl, rfl⟩, rfl, rfl, fun _ h => h⟩)
        have u := emit_up (.destroy e) (upE e (fun r => { r with dead := true }) s) T
        have sp3 := sp.trans sp2
        have i2 : Inv g.x E A H (upE e (fun r => { r with dead := true }) s) := by
          refine sp3.inv i (fun p q' hq => ?_) (fun p x s' hk hs' hd => .inl ?_) (fun _ => id) (fun _ => id)
          · rw [upE_shp'] at hq; split at hq
            · rename_i h; subst h
              cases hr : s.effs p with
              | none => rw [hr] at hq; cases hq
              | some r => rw [hr] at hq; cases hq; exact h1 p r.shp (shp_some hr)
            · exact h1 p q' hq
          · have hx : x ≠ e := by
              intro h; subst h
              rw [upE_shp', ite_eq_left rfl] at hs'
              cases hr : s.effs x with
              | none => rw [hr] at hs'; cases hs'
              | some r => rw [hr] at hs'; cases hs'; cases hd
            obtain ⟨⟨s0, k1, k2, k3⟩, q, k4, k5⟩ := h2 p x hx hk
            refine ⟨⟨s0, by rw [upE_shp', ite_eq_right hx]; exact k1, k2, k3⟩, ?_⟩
            rw [upE_shp']; split
            · rename_i h; subst h
              obtain ⟨r, m1, rfl⟩ := shp_inv k4
              rw [m1]; exact ⟨_, rfl, k5⟩
            · exact ⟨q, k4, k5⟩
        exact ⟨(UpV.of' (g := g) i2.vl u rfl ⟨rfl, rfl⟩).inv i2, sp3.ctx.trans u.ctx⟩
      split
      · rename_i p _
        refine key _ (upE_kids_sp p (fun l => l.filter (fun x => x ≠ e)) st) (fun p' q' hq => ?_) (fun p' x hx hk => ?_)
        · rw [upE_shp'] at hq; split at hq
          · rename_i h; subst h
            cases hr : st.effs p' with
            | none => rw [hr] at hq; cases hq
            | some r => rw [hr] at hq; cases hq; exact ⟨_, shp_some hr, fun x hx => (List.mem_filter.mp hx).1⟩
          · exact ⟨q', hq, fun _ h => h⟩
        · obtain ⟨⟨s0, h1, h2, h3⟩, q, h4, h5⟩ := hk
          refine ⟨?_, ?_⟩
          · rw [upE_shp']; split
            · rename_i h; subst h
              obtain ⟨r, k1, rfl⟩ := shp_inv h1
              rw [k1]; exact ⟨_, rfl, h2, h3⟩
            · exact ⟨s0, h1, h2, h3⟩
          · rw [upE_shp']; split
            · rename_i h; subst h
              obtain ⟨r, k1, rfl⟩ := shp_inv h4
              rw [k1]; exact ⟨_, rfl, List.mem_filter.mpr ⟨h5, by simpa using hx⟩⟩
            · exact ⟨q, h4, h5⟩
      · exact key st ⟨fun x r hr => ⟨r, hr, rfl, fun _ => rfl, id, id, id, ⟨rfl, rfl⟩, rfl, rfl, fun _ h => h⟩, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (fun p q hq => ⟨q, hq, fun _ h => h⟩) (fun _ _ _ h => h)
  · exact ⟨i, .refl _ _⟩

/-- `x` exists and is destroyed. -/
def Dd (st : TS V X R) (x : Nat) : Prop := ∀ r, st.effs x = some r → r.dead = true

theorem Good.ok {P : Nat → Prop} {p : Bool} {a b : TS V X R} (h : Good P p a b) (k : Ok b) : Ok a := k.imp (live_of h.exc) (live_of h.dry)

variable (g)

theorem fuel_ok (t : T V X) (st : TS V X R) : ¬ Ok (go g 0 t st) := by unfold go; rintro (h | h) <;> cases h

theorem fuel_exc (t : T V X) (st : TS V X R) : (go g 0 t st).exc = true := by unfold go; rfl

/-- DestroyEffect and step 2 of DestroyEffectChildren (sec-destroyeffect, sec-destroyeffectchildren) keep the invariant,
  also while an exception propagates. -/
theorem kill_inv : ∀ n : Nat, (∀ (e : Nat) (st : TS V X R) (E A H T : Nat → Prop), WF st → Inv g.x E A H st → Ok (go g n (.destroyE e) st) →
      Inv g.x E A H (go g n (.destroyE e) st) ∧ Ctx T st (go g n (.destroyE e) st) ∧ Dd (go g n (.destroyE e) st) e) ∧
    (∀ (cs : List Nat) (st : TS V X R) (E A H T : Nat → Prop), WF st →
      Inv g.x (fun x => E x ∨ (x ∈ cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root)) (fun x => A x ∨ (x ∈ cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root)) H st →
      Ok (go g n (.kill cs) st) → Inv g.x E A H (go g n (.kill cs) st) ∧ Ctx T st (go g n (.kill cs) st)) := by
  intro n
  induction n with
  | zero => exact ⟨fun e st _ _ _ _ _ _ h => (fuel_ok g _ _ h).elim, fun e st _ _ _ _ _ _ h => (fuel_ok g _ _ h).elim⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro e st E A H T w i hx
      cases hr : st.effs e with
      | none =>
        have h : go g (n + 1) (.destroyE e) st = st := by unfold go; rw [hr]
        rw [h]; exact ⟨i, .refl _ _, fun r h => by rw [hr] at h; cases h⟩
      | some r =>
        cases hd : r.dead with
        | true =>
          have h : go g (n + 1) (.destroyE e) st = st := by unfold go; rw [hr]; simp [hd]
          rw [h]; exact ⟨i, .refl _ _, fun q h => by rw [hr] at h; cases h; exact hd⟩
        | false =>
          have h : go g (n + 1) (.destroyE e) st = markDead e (tear g e (go g n (.kill r.kids) (upE e (fun r => { r with kids := [] }) st))) := by
            conv => lhs; unfold go
            rw [hr]; simp [hd]
          rw [h] at hx ⊢
          have i1 := cut_inv (e := e) r.kids (fun _ => []) (fun _ _ h => by cases h) (fun q hq x hx _ => by rw [hr] at hq; cases hq; exact hx) i
          have sp := upE_kids_sp e (fun _ => []) st
          have w1 : WF (upE e (fun r => { r with kids := [] }) st) := (upE_step' e (fun r => { r with kids := [] }) st (fun r => .refl r) (fun _ => rfl)).wf w
          have hro : ∀ x, (∃ s, (upE e (fun r => { r with kids := [] }) st).shp x = some s ∧ s.k ≠ .root) ↔ (∃ s, st.shp x = some s ∧ s.k ≠ .root) := by
            intro x; rw [upE_shp']; split
            · rename_i h; subst h; rw [hr, shp_some hr]; simp [Ef.shp]
            · rfl
          generalize upE e (fun r => { r with kids := [] }) st = a1 at i1 sp w1 hro hx ⊢
          have i1 : Inv g.x (fun x => E x ∨ (x ∈ r.kids ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) (fun x => A x ∨ (x ∈ r.kids ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) H a1 := by
            simp only [hro]; exact i1
          have gk := go_good g n (.kill r.kids) a1 w1 trivial
          have fin := finish_good g e gk.wf
          have hx2 : Ok (go g n (.kill r.kids) a1) := fin.ok hx
          obtain ⟨i2, c2⟩ := ih2 r.kids a1 E A H T w1 i1 hx2
          generalize go g n (.kill r.kids) a1 = a2 at i2 c2 hx ⊢
          obtain ⟨u3, _⟩ := tear_up (T := T) g e i2.vl
          obtain ⟨i4, c4⟩ := markDead_inv (T := T) (e := e) (u3.inv i2)
          refine ⟨i4, ((sp.ctx.trans c2).trans u3.up.ctx).trans c4, fun q hq => ?_⟩
          obtain ⟨_, _, _, _, _, m6⟩ := markDead_ok e (tear g e a2)
          cases ht : (tear g e a2).effs e with
          | none =>
            have : markDead e (tear g e a2) = tear g e a2 := by unfold markDead; rw [ht]
            rw [this, ht] at hq; cases hq
          | some q0 =>
            cases hq0 : q0.dead with
            | true => rw [(m6 q0 ht).1 hq0, ht] at hq; cases hq; exact hq0
            | false =>
              obtain ⟨r', k1, k2, _⟩ := (m6 q0 ht).2 hq0
              rw [k1] at hq; cases hq; exact k2.2.2.2.2.2.1
    · intro cs st E A H T w i hx
      cases cs with
      | nil =>
        unfold go
        exact ⟨i.weak (fun _ _ _ _ _ h => h.elim id (fun h => by cases h.1)) (fun _ _ h => h.elim id (fun h => by cases h.1)) (fun _ _ _ => id), .refl _ _⟩
      | cons c cs =>
        unfold go at hx ⊢
        by_cases hk : (st.effs c).any (·.k = .root) = true
        · rw [ite_eq_left hk] at hx ⊢
          have hroot : ∀ r, st.effs c = some r → r.k = .root := fun r hr => by rw [hr] at hk; simpa using hk
          obtain ⟨i1, sp⟩ := detach_inv hroot i
          have w1 := (detach_step c st).wf w
          generalize detach c st = a1 at i1 sp w1 hx ⊢
          have hcr : ∃ s, st.shp c = some s ∧ s.k = .root := by
            cases hr : st.effs c with
            | none => rw [hr] at hk; cases hk
            | some r => exact ⟨_, shp_some hr, hroot r hr⟩
          have mv : ∀ (P : Nat → Prop) x, P x ∨ (x ∈ c :: cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root) → P x ∨ (x ∈ cs ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root) := by
            intro P x h
            refine h.imp id (fun ⟨h1, s, h2, h3⟩ => ?_)
            rcases List.mem_cons.mp h1 with h1 | h1
            · subst h1; obtain ⟨s', m1, m2⟩ := hcr; rw [m1] at h2; cases h2; exact absurd m2 h3
            · obtain ⟨s', m1, m2, _⟩ := (sp.ctx (T := T)).ki x s h2
              exact ⟨h1, s', m1, by rw [m2]; exact h3⟩
          obtain ⟨i2, c2⟩ := ih2 cs a1 E A H T w1 (i1.weak (fun x _ _ _ _ => mv E x) (fun x _ => mv A x) (fun _ _ _ => id)) hx
          exact ⟨i2, sp.ctx.trans c2⟩
        · rw [ite_eq_right hk] at hx ⊢
          have gd := go_good g n (.destroyE c) st w trivial
          have hx1 : Ok (go g n (.destroyE c) st) := (go_good g n (.kill cs) _ gd.wf trivial).ok hx
          obtain ⟨i1, c1, d1⟩ := ih1 c st _ _ H T w i hx1
          generalize go g n (.destroyE c) st = a1 at i1 c1 d1 gd hx ⊢
          have mv : ∀ (P : Nat → Prop) x s, a1.shp x = some s → s.dead = false → P x ∨ (x ∈ c :: cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root) →
              P x ∨ (x ∈ cs ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root) := by
            intro P x s hs hd h
            refine h.imp id (fun ⟨h1, s0, h2, h3⟩ => ?_)
            obtain ⟨s', m1, m2, _⟩ := c1.ki x s0 h2
            rcases List.mem_cons.mp h1 with h1 | h1
            · subst h1; obtain ⟨r, k1, rfl⟩ := shp_inv hs
              have := d1 r k1; have hd : r.dead = false := hd; rw [this] at hd; cases hd
            · exact ⟨h1, s', m1, by rw [m2]; exact h3⟩
          obtain ⟨i2, c2⟩ := ih2 cs a1 E A H T gd.wf (i1.weak (fun x s h1 h2 _ => mv E x s h1 h2) (fun x o => by obtain ⟨s, m1, m2⟩ := o.live; exact mv A x s m1 m2) (fun _ _ _ => id)) hx
          exact ⟨i2, c1.trans c2⟩

end

end SvelteReactivity.Pkg07Reactivity13
