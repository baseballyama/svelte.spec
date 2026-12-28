/-
  Annex D.1, package 07-reactivity-13: the invariant and the steps of a flush: ResolveRoots makes every marked effect that is
  open reachable from a root effect that waits; a step of the traversal loses no effect; the end of a ProcessBatch loses none.

  Clause references: sec-flushbatch, sec-processbatch, sec-resolveroots, sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.Pkg07Reactivity13Flow

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)

variable {V X R : Type}

/-- What the steps of a flush keep of the effects whose first run is in progress and of FlushCount. -/
structure Cn (T : Nat → Prop) (a b : TS V X R) : Prop where
  fresh : b.fresh = a.fresh
  nfl : a.nfl ≤ b.nfl
  next : a.next ≤ b.next
  ki : ∀ x s, a.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k ∧ (s.k ≠ .root → s'.parent = s.parent)
  fq : ∀ c, ¬ T c → (∃ q ∈ a.fresh, q.1 = c) → Fq a c → Fq b c

theorem Cn.refl (T : Nat → Prop) (a : TS V X R) : Cn T a a := ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ s h => ⟨s, h, rfl, fun _ => rfl⟩, fun _ _ _ h => h⟩

theorem Cn.trans {T : Nat → Prop} {a b c : TS V X R} (h : Cn T a b) (k : Cn T b c) : Cn T a c :=
  ⟨k.fresh.trans h.fresh, Nat.le_trans h.nfl k.nfl, Nat.le_trans h.next k.next,
    fun x s hs => let ⟨_, h1, h2, h5⟩ := h.ki x s hs; let ⟨s2, h3, h4, h6⟩ := k.ki x _ h1
      ⟨s2, h3, h4.trans h2, fun hk => (h6 (fun h => hk (h2.symm.trans h))).trans (h5 hk)⟩,
    fun c hc hf hq => k.fq c hc (by rw [h.fresh]; exact hf) (h.fq c hc hf hq)⟩

theorem Ctx.cn {T : Nat → Prop} {a b : TS V X R} (h : Ctx T a b) : Cn T a b := ⟨h.fresh, h.nfl, h.next, h.ki, h.fq⟩

/-- Every effect whose first run is in progress was created before the last flush started. -/
def HF (st : TS V X R) : Prop := ∀ q ∈ st.fresh, q.2 < st.nfl

theorem Cn.hf {T : Nat → Prop} {a b : TS V X R} (h : Cn T a b) (k : HF a) : HF b := fun q hq =>
  Nat.lt_of_lt_of_le (k q (by rw [← h.fresh]; exact hq)) h.nfl

/-- Coverage after a step that moves lists and removes marks. -/
theorem Cov.move {A A' H H' : Nat → Prop} {a b : TS V X R} (c : Cov A H a) (hs : b.shp = a.shp) (hn : ∀ x, NC b x → NC a x)
    (hb : ∀ x, Open a.shp x → Base A a x → Due A' b x ∨ ((H' x ∨ (NC b x → ¬ Br a.shp x ∧ Que b x)) ∧
      ((Br a.shp x → NC a x) → ∀ y, Open a.shp y → Kid a.shp x y → Due A' b y)))
    (hd : ∀ p y, Br a.shp p → NC a p → ¬ NC b p → Open a.shp y → Kid a.shp p y → Due A' b y)
    (hh : ∀ x, ¬ H' x → NC b x → ¬ H x)
    (hq : ∀ x, ¬ H' x → Open a.shp x → NC b x → ¬ Br a.shp x → Que a x → Due A' b x ∨ Que b x) : Cov A' H' b := by
  intro x hx o hnx
  rw [hs] at o ⊢
  rcases c x (hh x hx hnx) o (hn x hnx) with h | ⟨h1, h2⟩
  · have := h.lift (b := a) (Q := fun x => Due A' b x ∨ ((H' x ∨ (NC b x → ¬ Br a.shp x ∧ Que b x)) ∧
      ((Br a.shp x → NC a x) → ∀ y, Open a.shp y → Kid a.shp x y → Due A' b y))) hb (fun p y oy hky _ k1 k2 => by
        rcases k2 (oy.kid hky) with k | ⟨_, k⟩
        · by_cases hbr : Br a.shp p
          · by_cases hnp : NC b p
            · exact .inl (.down (hs ▸ hky) k (fun _ => hnp))
            · exact .inl (hd p y hbr (k1 hbr) hnp oy hky)
          · exact .inl (.down (hs ▸ hky) k (fun h => absurd (by rw [← hs]; exact h) hbr))
        · exact .inl (k k1 y oy hky)) o
    rcases this with k | ⟨k, _⟩
    · exact .inl k
    · rcases k with k | k
      · exact absurd k hx
      · exact .inr (k hnx)
  · rcases hq x hx o hnx h1 h2 with k | k
    · exact .inl k
    · exact .inr ⟨h1, k⟩

section
variable [Inhabited V] [DecidableEq V] [Keep V X] {g : G V X R}

/-- A new list of ProcessBatch operations whose elements come from the old ones. -/
theorem setF_rest {T : Nat → Prop} {F : List Pf} {st : TS V X R} (t : Tree Non st) (u : Bat st) (v : Vl g.x st)
    (hF : ∀ q ∈ F, ∃ q' ∈ st.frames, q'.b = q.b ∧ (∀ x ∈ q.ups, x ∈ q'.ups) ∧ ∀ x, x ∈ q.roots ∨ x ∈ q.nested → x ∈ q'.roots ∨ x ∈ q'.nested) :
    Tree Non { st with frames := F } ∧ Bat { st with frames := F } ∧ Vl g.x { st with frames := F } ∧ Cn T st { st with frames := F } := by
  obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := u
  refine ⟨⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, t.8, t.9⟩, ⟨u1, u2, fun q hq h => ?_, fun q hq => ?_, u6, u7, fun q hq => ?_⟩, ⟨v.1, v.2, ⟨v.3.1, v.3.2⟩, v.4⟩,
    ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ s h => ⟨s, h, rfl, fun _ => rfl⟩, fun _ _ _ h => h⟩⟩
  · obtain ⟨q', h1, h2, _⟩ := hF q hq; exact u3 q' h1 (h2.symm ▸ h)
  · obtain ⟨q', h1, h2, _⟩ := hF q hq; exact h2 ▸ u4 q' h1
  · obtain ⟨q', h1, _, h3, h4⟩ := hF q hq
    exact ⟨fun x hx => (u8 q' h1).1 x (h3 x hx), fun x hx => (u8 q' h1).2 x (h4 x hx)⟩

/-- Clearing the mark of a branch or root effect. -/
theorem clean_rest {T : Nat → Prop} {r : Nat} {q : Ef V X} {st : TS V X R} (t : Tree Non st) (u : Bat st) (v : Vl g.x st) (hr : st.effs r = some q) (hb : q.k.br = true) :
    let b := upE r (fun q => { q with st := .clean, left := none }) st
    Tree Non b ∧ Bat b ∧ Vl g.x b ∧ Cn T st b ∧ b.shp = st.shp ∧ (∀ x, NC b x ↔ NC st x ∧ x ≠ r) ∧ b.sched = st.sched ∧ b.unproc = st.unproc ∧ b.frames = st.frames ∧
      b.fresh = st.fresh ∧ b.nfl = st.nfl := by
  intro b
  have h1 : Sh st b := upE_sh (e := r) (f := fun q => { q with st := .clean, left := none }) (fun _ => rfl) st
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := upE_rest r (fun q => { q with st := .clean, left := none }) st
  have he : ∀ x, b.effs x = if x = r then some { q with st := .clean, left := none } else st.effs x := fun x => by
    show (upE _ _ st).effs x = _; rw [upE_eff, hr]; rfl
  have hk : Ks st b := by show Ks st (upE _ _ st); unfold upE; split <;> exact .refl _
  have hu : ∀ x, InU b x ↔ InU st x := fun x => by unfold InU; rw [show b.unproc = st.unproc from r2]
  refine ⟨h1.tree t, u.of r5 r1 r2 r6 r3 r7 (ki_eq h1.shp), ⟨by rw [show b.d = st.d from r8]; exact v.dr, fun x p hp hd hbp hs => ?_, ⟨fun x p hp hbp => ?_, by rw [h1.shp, hk.1]; exact arOk_congr hk.2 v.dp.ar⟩, fun x p hp => ?_⟩,
    ⟨h1.fresh, Nat.le_of_eq h1.nfl.symm, Nat.le_of_eq h1.next.symm, fun x s h => ⟨s, by rw [h1.shp]; exact h, rfl, fun _ => rfl⟩, fun c _ _ hq p hp hbp => ?_⟩, h1.shp, fun x => ?_, r1, r2, r3, h1.fresh, h1.nfl⟩
  · rw [he] at hp; split at hp
    · cases hp; have hbp : q.k.br = false := hbp; rw [hb] at hbp; cases hbp
    · rw [hu, show b.d = st.d from r8]; exact v.val x p hp hd hbp (by rw [← h1.stkE]; exact hs)
  · rw [he] at hp; split at hp
    · cases hp; exact v.dp.bd r q hr hb
    · exact v.dp.bd x p hp hbp
  · rw [h1.next]; rw [he] at hp; split at hp
    · rename_i h; subst h; exact v.lt x q hr
    · exact v.lt x p hp
  · rw [hu]; rw [he] at hp; split at hp
    · cases hp; have hbp : q.k.br = false := hbp; rw [hb] at hbp; cases hbp
    · exact hq p hp hbp
  · unfold NC; rw [he]; split
    · rename_i h; simp [h]
    · rename_i h; simp [h]

/-- A step of the traversal. `f'` is the new position; `Z`: the effects that the position does not hold any more. Each of
  them has no mark, or is a collected user effect, or is run now (`H'`); and its children are at the position, unless it
  was clean. -/
theorem walk_inv {H' Z T : Nat → Prop} {f f' : Pf} {fs : List Pf} {cl : Option Nat} {st : TS V X R} (hf : st.frames = f :: fs) (i : Inv g.x Non Non Non st)
    (hcl : ∀ r, cl = some r → ∃ q, st.effs r = some q ∧ q.k.br = true)
    (hb : f'.b = f.b) (hu : f'.ups = f.ups) (hr' : ∀ x, x ∈ f'.roots ∨ x ∈ f'.nested → x ∈ f.roots ∨ x ∈ f.nested)
    (hq : ∀ x, x ∈ f.effs → x ∈ f'.effs)
    (hpend : ∀ x, x ∈ f.roots ∨ x ∈ f.nested → (x ∈ f'.roots ∨ x ∈ f'.nested) ∨ Z x)
    (hhere : ∀ q ∈ f.todo, ∀ x, Kid st.shp q.1 x → x ∉ q.2 → Z x ∨ ∃ q' ∈ f'.todo, q'.1 = q.1 ∧ x ∉ q'.2)
    (hz1 : ∀ x, Z x → Open st.shp x → cl = some x ∨ H' x ∨ ¬ NC st x ∨ (¬ Br st.shp x ∧ x ∈ f'.effs))
    (hz2 : ∀ x, Z x → Open st.shp x → (Br st.shp x → NC st x) → ∀ y, Kid st.shp x y → ∃ q' ∈ f'.todo, q'.1 = x ∧ y ∉ q'.2)
    (hz3 : ∀ x, cl = some x → ∀ y, Kid st.shp x y → ∃ q' ∈ f'.todo, q'.1 = x ∧ y ∉ q'.2) :
    let b := (match cl with | some r => upE r (fun q => { q with st := .clean, left := none }) { st with frames := f' :: fs } | none => { st with frames := f' :: fs } : TS V X R)
    Inv g.x Non Non H' b ∧ Cn T st b ∧ b.frames = f' :: fs := by
  intro b
  have key : Tree Non b ∧ Bat b ∧ Vl g.x b ∧ Cn T st b ∧ b.shp = st.shp ∧ (∀ x, NC b x ↔ NC st x ∧ cl ≠ some x) ∧ b.sched = st.sched ∧ b.unproc = st.unproc ∧ b.frames = f' :: fs ∧
      b.fresh = st.fresh ∧ b.nfl = st.nfl := by
    obtain ⟨k1, k2, k3, k4⟩ := setF_rest (T := T) (F := f' :: fs) i.tree i.bat i.vl (fun q hq => by
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact ⟨f, by simp [hf], hb.symm, by rw [hu]; exact fun _ h => h, hr'⟩
      · exact ⟨q, by simp [hf, hq], rfl, fun _ h => h, fun _ h => h⟩)
    cases cl with
    | none => exact ⟨k1, k2, k3, k4, rfl, fun x => ⟨fun h => ⟨h, by simp⟩, fun h => h.1⟩, rfl, rfl, rfl, rfl, rfl⟩
    | some r =>
      obtain ⟨q, m1, m2⟩ := hcl r rfl
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := clean_rest (T := T) k1 k2 k3 (st := { st with frames := f' :: fs }) m1 m2
      exact ⟨n1, n2, n3, k4.trans n4, n5, fun x => (n6 x).trans ⟨fun h => ⟨h.1, fun h' => h.2 (Option.some.inj h').symm⟩, fun h => ⟨h.1, fun h' => h.2 (by rw [h'])⟩⟩, n7, n8, n9, n10, n11⟩
  clear_value b
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := key
  refine ⟨⟨n1, n2, n3, ?_⟩, n4, n9⟩
  have here : ∀ {x y}, Kid st.shp x y → (∃ q' ∈ f'.todo, q'.1 = x ∧ y ∉ q'.2) → Due Non b y := by
    rintro x y hk ⟨q', h1, h2, h3⟩
    exact .base (.inr (.inr (.inr (.inl ⟨f', by rw [n9]; simp, q', h1, by rw [n5, h2]; exact hk, h3⟩))))
  have hz : ∀ x, Z x → Open st.shp x → ((H' x ∨ (NC b x → ¬ Br st.shp x ∧ Que b x)) ∧ ((Br st.shp x → NC st x) → ∀ y, Open st.shp y → Kid st.shp x y → Due Non b y)) := by
    intro x hx o
    refine ⟨?_, fun h y _ hk => here hk (hz2 x hx o h y hk)⟩
    rcases hz1 x hx o with h | h | h | ⟨h, h'⟩
    · exact .inr (fun hn => absurd h ((n6 x).mp hn).2)
    · exact .inl h
    · exact .inr (fun hn => absurd ((n6 x).mp hn).1 h)
    · exact .inr (fun _ => ⟨h, .inr ⟨f', by rw [n9]; simp, .inl h'⟩⟩)
  refine i.cov.move n5 (fun x h => ((n6 x).mp h).1) (fun x o hbase => ?_) (fun p y hbr hnp hnb _ hk => ?_) (fun _ _ _ h => h) (fun x _ o hn hbr hQ => ?_)
  · rcases hbase with k | k | ⟨q, k1, k2⟩ | ⟨q, k1, q0, k2, k3, k4⟩ | ⟨k1, k2, k3⟩
    · exact k.elim
    · exact .inl (.base (.inr (.inl (by unfold Ex; rw [n5, n10, n11]; exact k))))
    · rw [hf] at k1
      rcases List.mem_cons.mp k1 with k1 | k1
      · subst k1
        rcases hpend x k2 with k | k
        · exact .inl (.base (.inr (.inr (.inl ⟨f', by rw [n9]; simp, k⟩))))
        · exact .inr (hz x k o)
      · exact .inl (.base (.inr (.inr (.inl ⟨q, by rw [n9]; simp [k1], k2⟩))))
    · rw [hf] at k1
      rcases List.mem_cons.mp k1 with k1 | k1
      · subst k1
        rcases hhere q0 k2 x k3 k4 with k | k
        · exact .inr (hz x k o)
        · exact .inl (here k3 k)
      · exact .inl (.base (.inr (.inr (.inr (.inl ⟨q, by rw [n9]; simp [k1], q0, k2, by rw [n5]; exact k3, k4⟩)))))
    · by_cases hc : cl = some x
      · exact .inr ⟨.inr (fun hn => absurd hc ((n6 x).mp hn).2), fun _ y _ hk => here hk (hz3 x hc y hk)⟩
      · exact .inl (.base (.inr (.inr (.inr (.inr ⟨by rw [n5]; exact k1, (n6 x).mpr ⟨k2, hc⟩, by unfold InQ InU at *; rw [n7, n8]; exact k3⟩)))))
  · have : cl = some p := Classical.byContradiction (fun h => hnb ((n6 p).mpr ⟨hnp, h⟩))
    exact here hk (hz3 p this y hk)
  · refine .inr ?_
    rcases hQ with h | ⟨q, k1, k2⟩
    · exact .inl (by unfold InQ InU at *; rw [n7, n8]; exact h)
    · rw [hf] at k1
      rcases List.mem_cons.mp k1 with k1 | k1
      · subst k1; exact .inr ⟨f', by rw [n9]; simp, k2.imp (hq x) (by rw [hu]; exact id)⟩
      · exact .inr ⟨q, by rw [n9]; simp [k1], k2⟩

/-- Coverage when the lists only grow. -/
theorem Cov.grow {A H H' : Nat → Prop} {a b : TS V X R} (c : Cov A H a) (hs : b.shp = a.shp) (hn : ∀ x, NC b x ↔ NC a x) (h4 : b.fresh = a.fresh) (h5 : a.nfl ≤ b.nfl)
    (hq : ∀ x, InQ a x → InQ b x)
    (hp : ∀ x, (∃ f ∈ a.frames, x ∈ f.roots ∨ x ∈ f.nested) → (∃ f ∈ b.frames, x ∈ f.roots ∨ x ∈ f.nested))
    (hh : ∀ x, (∃ f ∈ a.frames, ∃ q ∈ f.todo, Kid a.shp q.1 x ∧ x ∉ q.2) → (∃ f ∈ b.frames, ∃ q ∈ f.todo, Kid a.shp q.1 x ∧ x ∉ q.2))
    (hQ : ∀ x, ¬ H' x → Que a x → Que b x) (hH : ∀ x, H x → H' x) : Cov A H' b := by
  have hbase : ∀ x, Base A a x → Base A b x := by
    intro x h
    rcases h with k | ⟨q, k1, k2, k3⟩ | k | k | ⟨k1, k2, k3⟩
    · exact .inl k
    · exact .inr (.inl ⟨q, by rw [h4]; exact k1, Nat.lt_of_lt_of_le k2 h5, by rw [hs]; exact k3⟩)
    · exact .inr (.inr (.inl (hp x k)))
    · exact .inr (.inr (.inr (.inl (by rw [hs]; exact hh x k))))
    · exact .inr (.inr (.inr (.inr ⟨by rw [hs]; exact k1, (hn x).mpr k2, hq x k3⟩)))
  intro x hx o hnx
  rw [hs] at o ⊢
  exact (c x (fun h => hx (hH x h)) o ((hn x).mp hnx)).imp (fun h => h.mono hs (fun p _ => (hn p).mpr) (fun y _ hb => .base (hbase y hb)) o) (fun ⟨k1, k2⟩ => ⟨k1, hQ x hx k2⟩)

/-- Steps 1 to 4 of ProcessBatch (sec-processbatch). -/
theorem openB_inv {T : Nat → Prop} {b0 : Nat} {st : TS V X R} (hc : st.cur = some b0) (i : Inv g.x Non Non Non st) :
    Inv g.x Non Non Non (openB b0 st) ∧ Cn T st (openB b0 st) ∧ (openB b0 st).frames = ⟨b0, [], [], [], [], []⟩ :: st.frames ∧ (openB b0 st).coll = true := by
  -- the marks of [[Unprocessed]]
  have fold : ∀ (l : List (Nat × St)) (a : TS V X R), (∀ p ∈ l, p.2 ≠ .clean ∧ NonR a.shp p.1) →
      let m := l.foldl (fun s p => { upE p.1 (Ef.raiseTo p.2) s with sched := s.sched ++ [p.1] }) a
      m.shp = a.shp ∧ m.next = a.next ∧ m.fresh = a.fresh ∧ m.nfl = a.nfl ∧ m.act = a.act ∧ m.stk = a.stk ∧ m.ar = a.ar ∧ m.d = a.d ∧ m.frames = a.frames ∧ m.cur = a.cur ∧ m.bn = a.bn ∧
      (∀ x, x ∈ m.sched ↔ x ∈ a.sched ∨ ∃ s, (x, s) ∈ l) ∧ (∀ x, NC a x → NC m x) ∧ (∀ x, (∃ s, (x, s) ∈ l) → NC m x) ∧ (∀ x, NC m x → NC a x ∨ ∃ s, (x, s) ∈ l) ∧
      (∀ x r, a.effs x = some r → ∃ r', m.effs x = some r' ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ Rz r r') ∧
      (∀ x, (¬ ∃ s, (x, s) ∈ l) → m.effs x = a.effs x) := by
    intro l
    induction l with
    | nil => intro a _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x => ⟨.inl, fun h => h.elim id (fun ⟨_, h⟩ => nomatch h)⟩, fun _ h => h, fun x ⟨_, h⟩ => (nomatch h), fun _ h => .inl h, fun x r h => ⟨r, h, rfl, rfl, .refl r⟩, fun _ _ => rfl⟩
    | cons p l ih =>
      intro a h
      have hsh := upE_sh (e := p.1) (f := Ef.raiseTo p.2) (fun _ => rfl) a
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := upE_rest p.1 (Ef.raiseTo p.2) a
      have hstk : (upE p.1 (Ef.raiseTo p.2) a).stk = a.stk ∧ (upE p.1 (Ef.raiseTo p.2) a).ar = a.ar := by unfold upE; split <;> exact ⟨rfl, rfl⟩
      have hp := (h p (by simp))
      have hnr := nc_raise (e := p.1) hp.1 a
      have hex : ∃ r, a.effs p.1 = some r := by obtain ⟨s, h1, _⟩ := hp.2; exact shp_ex.mp ⟨s, h1⟩
      obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ := ih { upE p.1 (Ef.raiseTo p.2) a with sched := a.sched ++ [p.1] } (fun q hq => by
        have := h q (by simp [hq])
        exact ⟨this.1, by rw [show ({ upE p.1 (Ef.raiseTo p.2) a with sched := a.sched ++ [p.1] } : TS V X R).shp = a.shp from hsh.shp]; exact this.2⟩)
      rw [List.foldl_cons]
      refine ⟨m1.trans hsh.shp, m2.trans hsh.next, m3.trans hsh.fresh, m4.trans hsh.nfl, m5.trans hsh.act, m6.trans hstk.1, m7.trans hstk.2, m8.trans r8, m9.trans r3, m10.trans r5, m11.trans r7,
        fun x => ?_, fun x hx => m13 x ((hnr x).mpr (.inl hx)), fun x ⟨s, hs⟩ => ?_, fun x hx => ?_, fun x r hr => ?_, fun x hx => ?_⟩
      · rw [m12]
        show (x ∈ a.sched ++ [p.1] ∨ _) ↔ _
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((k | k) | ⟨s, k⟩)
          · exact .inl k
          · exact .inr ⟨p.2, .inl (by rw [k])⟩
          · exact .inr ⟨s, .inr k⟩
        · rintro (k | ⟨s, k | k⟩)
          · exact .inl (.inl k)
          · exact .inl (.inr (congrArg Prod.fst k))
          · exact .inr ⟨s, k⟩
      · rcases List.mem_cons.mp hs with hs | hs
        · exact m13 x ((hnr x).mpr (.inr ⟨congrArg Prod.fst hs, hex⟩))
        · exact m14 x ⟨s, hs⟩
      · rcases m15 x hx with k | ⟨s, k⟩
        · rcases (hnr x).mp k with k | ⟨k, _⟩
          · exact .inl k
          · exact .inr ⟨p.2, by rw [k]; exact List.mem_cons_self ..⟩
        · exact .inr ⟨s, List.mem_cons_of_mem _ k⟩
      · obtain ⟨r', k1, k2, k3, k4⟩ := raise_rec hp.1 a x r hr
        obtain ⟨r2, n1, n2, n3, n4⟩ := m16 x r' k1
        refine ⟨r2, n1, n2.trans k2, n3.trans k3, n4.1 ∘ k4.1, fun hc => (n4.2 hc).trans (k4.2 (Classical.byContradiction (fun hn => ?_)))⟩
        obtain ⟨q, z1, z2⟩ := m13 x ⟨r', k1, hn⟩
        rw [n1] at z1; cases z1; exact z2 hc
      · rw [m17 x (fun ⟨s, k⟩ => hx ⟨s, List.mem_cons_of_mem _ k⟩)]
        show (upE _ _ a).effs x = _
        rw [upE_eff, ite_eq_right (fun h => hx ⟨p.2, by rw [h]; exact List.mem_cons_self ..⟩)]
  obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := i.bat
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ := fold st.unproc st (fun p hp => u7 p.1 p.2 hp)
  unfold openB; dsimp only
  generalize List.foldl _ st st.unproc = m at m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 ⊢
  have hback : ∀ {x r'}, m.effs x = some r' → ∃ r, st.effs x = some r ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ Rz r r' ∧ r'.shp = r.shp := by
    intro x r' hr
    have h1 := shp_some hr; rw [m1] at h1
    obtain ⟨r, h2, h3⟩ := shp_inv h1
    obtain ⟨q, k1, k2, k3, k4⟩ := m16 x r h2
    rw [hr] at k1; cases k1
    exact ⟨r, h2, k2, k3, k4, h3.symm⟩
  have hlt : b0 < st.bn := u6 b0 hc
  refine ⟨⟨i.tree.of m1 m2 m3 m4 (by show ∀ x, m.act = some x → _; rw [m5]; exact i.tree.act) (by show ∀ f ∈ m.stk, _; rw [m6]; exact i.tree.sact), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨by show DReach g.x m.d; rw [m8]; exact i.vl.dr, ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨m3, Nat.le_of_eq m4.symm, Nat.le_of_eq m2.symm, fun x s h => ⟨s, by show m.shp x = _; rw [m1]; exact h, rfl, fun _ => rfl⟩, ?_⟩, rfl, rfl⟩
  · intro h; have h : m.cur = none := h; rw [m10, hc] at h; cases h
  · exact fun _ => rfl
  · intro f _ _; show some b0 = m.cur; rw [m10, hc]
  · intro f hf; show f.b < m.bn; rw [m11]
    rcases List.mem_cons.mp hf with hf | hf
    · subst hf; exact hlt
    · exact u4 f hf
  · intro v hv; have hv : m.cur = some v := hv; rw [m10] at hv; show v < m.bn; rw [m11]; exact u6 v hv
  · intro x s h; cases h
  · intro f hf
    show (∀ x ∈ f.ups, NonR m.shp x) ∧ ∀ x, x ∈ f.roots ∨ x ∈ f.nested → Rt m.shp x
    rw [m1]
    rcases List.mem_cons.mp hf with hf | hf
    · subst hf; exact ⟨fun x h => (by cases h), fun x h => (by rcases h with h | h <;> cases h)⟩
    · exact u8 f hf
  · intro x r' hr hd hb hs
    obtain ⟨r, h1, h2, h3, h4, h5⟩ := hback hr
    obtain ⟨v1, v2⟩ := i.vl.val x r h1 (by rw [← show r'.dead = r.dead from congrArg Shp.dead h5]; exact hd) (by rw [← show r'.k = r.k from congrArg Shp.k h5]; exact hb)
      (by unfold stkE at *; rw [← m6]; exact hs)
    refine ⟨v1.imp (fun k => h3.trans k) h4.1, fun hcl => ?_⟩
    have hnm : ¬ NC m x := by rintro ⟨q, k1, k2⟩; rw [show m.effs x = some r' from hr] at k1; cases k1; exact k2 hcl
    have : r.st = .clean := Classical.byContradiction (fun h => hnm (m13 x ⟨r, h1, h⟩))
    rcases v2 this with k | k
    · exact absurd (m14 x k) hnm
    · refine .inr ?_
      show Seen m.d x r'
      rw [m8]; exact k.of h2 (h4.2 hcl) (fun _ _ h => h)
  · intro x r' hr hb
    obtain ⟨r, h1, h2, _, _, h5⟩ := hback hr
    rw [h2]; exact i.vl.dp.bd x r h1 (by rw [← show r'.k = r.k from congrArg Shp.k h5]; exact hb)
  · show ArOk m.shp m.ar m.stk; rw [m1, m6, m7]; exact i.vl.dp.ar
  · intro x r' hr
    obtain ⟨r, h1, _⟩ := hback hr
    show x < m.next; rw [m2]; exact i.vl.lt x r h1
  · intro x hx o hn
    have hn : NC m x := hn
    rcases m15 x hn with h | h
    · have o : Open st.shp x := by rw [← m1]; exact o
      refine (i.cov x hx o h).imp (fun k => k.mono (b := { m with view := some b0, proc := some b0, coll := true, unproc := [], frames := ⟨b0, [], [], [], [], []⟩ :: st.frames }) m1 (fun p _ h => m13 p h) (fun y _ hb => .base ?_) o) (fun ⟨k1, k2⟩ => ⟨by show ¬ Br m.shp x; rw [m1]; exact k1, ?_⟩)
      · rcases hb with k | k | ⟨f, k1, k2⟩ | ⟨f, k1, q, k2, k3, k4⟩ | ⟨k1, k2, k3⟩
        · exact .inl k
        · refine .inr (.inl ?_)
          show ∃ q ∈ m.fresh, q.2 < m.nfl ∧ Below m.shp q.1 y
          rw [m3, m4, m1]; exact k
        · exact .inr (.inr (.inl ⟨f, List.mem_cons_of_mem _ k1, k2⟩))
        · refine .inr (.inr (.inr (.inl ⟨f, List.mem_cons_of_mem _ k1, q, k2, ?_, k4⟩)))
          show Kid m.shp q.1 y; rw [m1]; exact k3
        · refine .inr (.inr (.inr (.inr ⟨?_, m13 y k2, .inl ((m12 y).mpr k3)⟩)))
          show ∃ s, m.shp y = some s ∧ _; rw [m1]; exact k1
      · rcases k2 with k | ⟨f, k1, k2⟩
        · exact .inl (.inl ((m12 x).mpr k))
        · exact .inr ⟨f, List.mem_cons_of_mem _ k1, k2⟩
    · obtain ⟨s, h⟩ := h
      refine due_or_que (.inl ((m12 x).mpr (.inr ⟨s, h⟩))) hn ?_
      show NonR m.shp x; rw [m1]; exact (u7 x s h).2
  · intro c _ _ hq r' hr hb
    obtain ⟨r, h1, _, _, _, h5⟩ := hback hr
    obtain ⟨k1, k2, k3⟩ := hq r h1 (by rw [← show r'.k = r.k from congrArg Shp.k h5]; exact hb)
    have : m.effs c = st.effs c := m17 c k3
    have hr : m.effs c = some r' := hr
    rw [this, h1] at hr; cases hr
    exact ⟨k1, k2, fun ⟨s, h⟩ => by cases h⟩

/-! ### ResolveRoots -/

/-- What ResolveRoots changes: marks of branch and root effects, and the lists of root effects. -/
structure Rl (a b : TS V X R) : Prop where
  sh : Sh a b
  ks : Ks a b
  d : b.d = a.d
  unproc : b.unproc = a.unproc
  cur : b.cur = a.cur
  view : b.view = a.view
  bn : b.bn = a.bn
  nc : ∀ x, NC a x → NC b x
  pl : ∀ x r, a.effs x = some r → r.k.br = false → b.effs x = some r
  dp : ∀ x r', b.effs x = some r' → ∃ r, a.effs x = some r ∧ r'.deps = r.deps
  fr : ∀ f fs, a.frames = f :: fs → ∃ f', b.frames = f' :: fs ∧ f'.b = f.b ∧ f'.todo = f.todo ∧ f'.effs = f.effs ∧ f'.ups = f.ups ∧
    (∀ x, x ∈ f.roots ∨ x ∈ f.nested → x ∈ f'.roots ∨ x ∈ f'.nested)

theorem Rl.refl (a : TS V X R) : Rl a a :=
  ⟨.refl a, .refl a, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h _ => h, fun _ r h => ⟨r, h, rfl⟩, fun f _ h => ⟨f, h, rfl, rfl, rfl, rfl, fun _ h => h⟩⟩

theorem Rl.trans {a b c : TS V X R} (h : Rl a b) (k : Rl b c) : Rl a c := by
  refine ⟨h.sh.trans k.sh, h.ks.trans k.ks, k.d.trans h.d, k.unproc.trans h.unproc, k.cur.trans h.cur, k.view.trans h.view, k.bn.trans h.bn, fun x => k.nc x ∘ h.nc x,
    fun x r hr hb => k.pl x r (h.pl x r hr hb) hb, fun x r' hr => ?_, fun f fs hf => ?_⟩
  · obtain ⟨r1, h1, h2⟩ := k.dp x r' hr
    obtain ⟨r2, h3, h4⟩ := h.dp x r1 h1
    exact ⟨r2, h3, h2.trans h4⟩
  · obtain ⟨f1, a1, a2, a3, a4, a5, a6⟩ := h.fr f fs hf
    obtain ⟨f2, b1, b2, b3, b4, b5, b6⟩ := k.fr f1 fs a1
    exact ⟨f2, b1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, fun x hx => b6 x (a6 x hx)⟩

theorem Rl.back {a b : TS V X R} (h : Rl a b) {x : Nat} {r' : Ef V X} (hr : b.effs x = some r') (hb : r'.k.br = false) : a.effs x = some r' := by
  have h1 := shp_some hr; rw [h.sh.shp] at h1
  obtain ⟨r, h2, h3⟩ := shp_inv h1
  have : r.k.br = false := by rw [show r.k = r'.k from congrArg Shp.k h3]; exact hb
  have h4 := h.pl x r h2 this
  rw [hr] at h4; cases h4; exact h2

theorem Rl.vl {a b : TS V X R} (h : Rl a b) (v : Vl g.x a) : Vl g.x b := by
  refine ⟨by rw [h.d]; exact v.dr, fun x r hr hd hb hs => ?_, ⟨fun x r hr hb => ?_, by rw [h.sh.shp, h.ks.1]; exact arOk_congr h.ks.2 v.dp.ar⟩, fun x r hr => ?_⟩
  · unfold InU; rw [h.unproc, h.d]; exact v.val x r (h.back hr hb) hd hb (by rw [← h.sh.stkE]; exact hs)
  · obtain ⟨r0, h1, h2⟩ := h.dp x r hr
    have h3 := shp_some hr; rw [h.sh.shp, shp_some h1] at h3
    rw [h2]; exact v.dp.bd x r0 h1 (by rw [show r0.k = r.k from congrArg Shp.k (Option.some.inj h3)]; exact hb)
  · obtain ⟨r0, h1, _⟩ := h.dp x r hr; rw [h.sh.next]; exact v.lt x r0 h1

theorem Rl.cn {T : Nat → Prop} {a b : TS V X R} (h : Rl a b) : Cn T a b :=
  ⟨h.sh.fresh, Nat.le_of_eq h.sh.nfl.symm, Nat.le_of_eq h.sh.next.symm, fun x s hs => ⟨s, by rw [h.sh.shp]; exact hs, rfl, fun _ => rfl⟩,
    fun c _ _ hq r hr hb => by unfold InU; rw [h.unproc]; exact hq r (h.back hr hb) hb⟩

/-- `Bat` after ResolveRoots, if the lists of root effects hold root effects. -/
theorem Rl.bat {a b : TS V X R} (h : Rl a b) (u : Bat a) (hsc : a.cur = none → b.sched = []) (hne : a.frames ≠ [])
    (hR : ∀ f ∈ b.frames, ∀ x, x ∈ f.roots ∨ x ∈ f.nested → Rt a.shp x) : Bat b := by
  obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := u
  cases hf : a.frames with
  | nil => exact absurd hf hne
  | cons f fs =>
    obtain ⟨f', a1, a2, a3, a4, a5, a6⟩ := h.fr f fs hf
    rw [hf] at u3 u4 u8
    refine ⟨fun hc => ?_, fun hv => ?_, fun q hq hc => ?_, fun q hq => ?_, fun v hv => ?_, fun x s hx => ?_, fun q hq => ?_⟩
    · rw [h.cur] at hc; exact ⟨hsc hc, by rw [h.unproc]; exact (u1 hc).2⟩
    · rw [h.view, h.cur] at hv; rw [h.unproc]; exact u2 hv
    · rw [h.view, h.cur]; rw [h.cur] at hc; rw [a1] at hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact u3 f (by simp) (a2 ▸ hc)
      · exact u3 q (by simp [hq]) hc
    · rw [h.bn]; rw [a1] at hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; rw [a2]; exact u4 f (by simp)
      · exact u4 q (by simp [hq])
    · rw [h.cur] at hv; rw [h.bn]; exact u6 v hv
    · rw [h.unproc] at hx; rw [h.sh.shp]; exact u7 x s hx
    · rw [h.sh.shp]; refine ⟨?_, hR q hq⟩
      rw [a1] at hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; rw [a5]; exact (u8 f (by simp)).1
      · exact (u8 q (by simp [hq])).1

/-- A marked root effect that is not destroyed waits in a list of root effects. -/
theorem Due.root {A : Nat → Prop} {st : TS V X R} (t : Tree Non st) {x : Nat} (h : Due A st x) (hr : Rt st.shp x) :
    A x ∨ ∃ f ∈ st.frames, x ∈ f.roots ∨ x ∈ f.nested := by
  obtain ⟨s, h1, h2⟩ := hr
  have hk : ∀ p, ¬ Kid st.shp p x := by rintro p ⟨⟨s', k1, k2, _⟩, _⟩; rw [h1] at k1; cases k1; exact k2 h2
  cases h with
  | base h =>
    rcases h with k | ⟨q, k1, _, k3⟩ | k | ⟨_, _, _, _, k, _⟩ | ⟨⟨s', k1, k2⟩, _⟩
    · exact .inl k
    · exfalso
      cases k3 with
      | refl => obtain ⟨_, ⟨s', m1, m2, _⟩, _⟩ := t.frs q k1; rw [h1] at m1; cases m1; exact m2 h2
      | sub m1 m2 _ _ => rw [h1] at m1; cases m1; exact m2 h2
    · exact .inr k
    · exact absurd k (hk _)
    · rw [h1] at k1; cases k1; rw [h2] at k2; cases k2
  | down h _ _ => exact absurd h (hk _)

/-- The assumption that `a` is `Due` is of no use for effects with smaller numbers. -/
theorem Due.lower {a : Nat} {st : TS V X R} (t : Tree Non st) {y : Nat} (h : Due (· = a) st y) : y < a → Due Non st y := by
  induction h with
  | base h => intro hl; exact .base (h.imp (fun h => absurd h (Nat.ne_of_lt hl)) id)
  | down h1 _ h3 ih =>
    intro hl
    obtain ⟨⟨s, k1, _, k3⟩, _⟩ := id h1
    exact .down h1 (ih (Nat.lt_trans (t.par k1 k3) hl)) h3

theorem Cov.cut {a : Nat} {A' H : Nat → Prop} {st : TS V X R} (c : Cov (· = a) H st) (h : Open st.shp a → Due A' st a) : Cov A' H st := by
  intro x hx o hn
  refine (c x hx o hn).imp (fun k => ?_) id
  refine k.mono rfl (fun _ _ h => h) (fun y oy hb => ?_) o
  rcases hb with k | k
  · subst k; exact h oy
  · exact .base (.inr k)

/-- Steps 2.c and 2.d of ResolveRoots (sec-resolveroots). -/
theorem climb_inv : ∀ (n a : Nat) (st : TS V X R), a < n → (∃ r, st.effs a = some r) → HF st → st.frames ≠ [] → Inv g.x Non (· = a) Non st →
    (Rt st.shp a → (∃ s p, st.shp a = some s ∧ s.parent = some p) → Due Non st a) →
    Inv g.x Non Non Non (climb n a st) ∧ Rl st (climb n a st) ∧ (climb n a st).sched = st.sched ∧ (climb n a st).frames ≠ []
  | 0, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, a, st, han, ⟨ra, hra⟩, hHF, hne, i, hrt => by
    obtain ⟨f, fs, hf⟩ : ∃ f fs, st.frames = f :: fs := by cases h : st.frames with
      | nil => exact absurd h hne
      | cons f fs => exact ⟨f, fs, rfl⟩
    -- a step to the parent
    have up : ∀ p A', ra.parent = some p → (∀ q, st.shp p = some q → Kid st.shp p a → Open st.shp p → Due A' st a) → Open st.shp a → Due A' st a ∨ Due Non st a := by
      intro p A' hp h o
      by_cases hk : ra.k = .root
      · exact .inr (hrt ⟨_, shp_some hra, hk⟩ ⟨_, p, shp_some hra, hp⟩)
      · obtain ⟨s, m1, m2⟩ := o.live
        rw [shp_some hra] at m1; cases m1
        rcases i.tree.att (shp_some hra) m2 hk hp with k | ⟨q, k1, k2⟩ | k
        · obtain ⟨_, q, k1, _⟩ := id k; exact .inl (h q k1 k (o.kid k))
        · exact .inr (.base (.inr (.inl ⟨q, k1, hHF q k1, by rw [k2]; exact .refl⟩)))
        · exact k.elim
    unfold climb; rw [hra]; dsimp only [Option.bind_some]
    split
    · rename_i hp
      have hroot : Rt st.shp a := by
        refine ⟨_, shp_some hra, Classical.byContradiction (fun hk => ?_)⟩
        obtain ⟨p, k⟩ := i.tree.top (shp_some hra) hk; rw [show ra.parent = some p from k] at hp; cases hp
      have hup : upF (fun f => { f with roots := f.roots ++ [a] }) st = { st with frames := { f with roots := f.roots ++ [a] } :: fs } := by unfold upF; rw [hf]
      rw [hup]
      have rl : Rl st { st with frames := { f with roots := f.roots ++ [a] } :: fs } :=
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .refl _, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h _ => h, fun _ r h => ⟨r, h, rfl⟩, fun f' fs' h => by
          rw [hf] at h; cases h; exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun x hx => hx.imp (List.mem_append_left _) id⟩⟩
      refine ⟨⟨rl.sh.tree i.tree, rl.bat i.bat (fun hc => (i.bat.u1 hc).1) hne (fun q hq x hx => ?_), rl.vl i.vl, ?_⟩, rl, rfl, by simp⟩
      · rcases List.mem_cons.mp hq with hq | hq
        · subst hq
          rcases hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact (i.bat.u8 f (by simp [hf])).2 x (.inl hx)
            · rw [List.mem_singleton.mp hx]; exact hroot
          · exact (i.bat.u8 f (by simp [hf])).2 x (.inr hx)
        · exact (i.bat.u8 q (by simp [hf, hq])).2 x hx
      · have : Cov (· = a) Non { st with frames := { f with roots := f.roots ++ [a] } :: fs } := by
          refine i.cov.grow rfl (fun _ => Iff.rfl) rfl (Nat.le_refl _) (fun _ h => h) (fun x ⟨q, k1, k2⟩ => ?_) (fun x ⟨q, k1, k2⟩ => ?_) (fun x _ hQ => ?_) (fun _ => id)
          · rw [hf] at k1
            rcases List.mem_cons.mp k1 with k1 | k1
            · subst k1; exact ⟨_, List.mem_cons_self .., k2.imp (List.mem_append_left _) id⟩
            · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
          · rw [hf] at k1
            rcases List.mem_cons.mp k1 with k1 | k1
            · subst k1; exact ⟨_, List.mem_cons_self .., k2⟩
            · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
          · refine hQ.imp id (fun ⟨q, k1, k2⟩ => ?_)
            rw [hf] at k1
            rcases List.mem_cons.mp k1 with k1 | k1
            · subst k1; exact ⟨_, List.mem_cons_self .., k2⟩
            · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
        exact this.cut (fun _ => .base (.inr (.inr (.inl ⟨_, List.mem_cons_self .., .inl (List.mem_append_right _ (by simp))⟩))))
    · rename_i p hp
      have hpa : p < a := i.tree.par (shp_some hra) hp
      obtain ⟨sp, hsp⟩ := (i.tree.lt p).mpr (Nat.lt_trans hpa (i.vl.lt a ra hra))
      obtain ⟨rp, hrp, rfl⟩ := shp_inv hsp
      rw [hrp]; dsimp only
      split
      · rename_i hbr
        split
        · -- the parent has a mark: it is covered
          rename_i hnc
          refine ⟨⟨i.tree, i.bat, i.vl, i.cov.cut (fun o => (up p Non hp (fun q _ hk op => ?_) o).elim id id)⟩, .refl _, rfl, hne⟩
          have hNp : NC st p := ⟨rp, hrp, hnc⟩
          refine .down hk ?_ (fun _ => hNp)
          rcases i.cov p id op hNp with k | ⟨k, _⟩
          · exact k.lower i.tree hpa
          · exact absurd ⟨_, hsp, hbr⟩ k
        · rename_i hcl
          have hcl : rp.st = .clean := by simpa using hcl
          -- the mark of the parent
          generalize hb : (if rp.k = .root ∧ rp.parent.isSome then upF (fun f => { f with nested := f.nested ++ [p] }) (upE p (fun r => { r with st := .dirty }) st)
            else upE p (fun r => { r with st := .dirty }) st) = b
          have hsh := upE_sh (e := p) (f := fun r => { r with st := St.dirty }) (fun _ => rfl) st
          obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := upE_rest p (fun r => { r with st := .dirty }) st
          have hks : Ks st (upE p (fun r => { r with st := .dirty }) st) := by unfold upE; split <;> exact .refl _
          have he := upE_eff p (fun r => { r with st := St.dirty }) st
          rw [hrp] at he
          generalize upE p (fun r => { r with st := .dirty }) st = a1 at hb hsh r1 r2 r3 r4 r5 r6 r7 r8 hks he
          have hfields : ∃ f', b.frames = f' :: fs ∧ f'.b = f.b ∧ f'.todo = f.todo ∧ f'.effs = f.effs ∧ f'.ups = f.ups ∧ f'.roots = f.roots ∧
              (∀ x, x ∈ f'.nested ↔ x ∈ f.nested ∨ (x = p ∧ rp.k = .root ∧ rp.parent.isSome = true)) ∧ b = { a1 with frames := b.frames } := by
            rw [← hb]; split
            · rename_i h
              refine ⟨{ f with nested := f.nested ++ [p] }, ?_, rfl, rfl, rfl, rfl, rfl, fun x => ?_, ?_⟩
              · unfold upF; rw [r3, hf]
              · simp [h]
              · unfold upF; rw [r3, hf]
            · rename_i h
              exact ⟨f, r3.trans hf, rfl, rfl, rfl, rfl, rfl, fun x => ⟨.inl, fun k => k.elim id (fun k => absurd k.2 h)⟩, rfl⟩
          clear hb
          obtain ⟨f', b1, b2, b3, b4, b5, b6, b7, b8⟩ := hfields
          have beff : ∀ x, b.effs x = if x = p then some { rp with st := .dirty } else st.effs x := fun x => by rw [b8]; exact he x
          have bshp : b.shp = st.shp := by rw [b8]; exact hsh.shp
          have bs : b.sched = st.sched := by rw [b8]; exact r1
          have hnc : ∀ x, NC b x ↔ NC st x ∨ x = p := by
            intro x; unfold NC; rw [beff]; split
            · rename_i h; simp [h]
            · rename_i h; simp [h]
          have rl : Rl st b := by
            refine ⟨by rw [b8]; exact ⟨hsh.shp, hsh.next, hsh.fresh, hsh.nfl, hsh.act, hsh.stk⟩, by rw [b8]; exact hks, by rw [b8]; exact r8, by rw [b8]; exact r2, by rw [b8]; exact r5, by rw [b8]; exact r6, by rw [b8]; exact r7,
              fun x h => (hnc x).mpr (.inl h), fun x r hr hb => ?_, fun x r' hr => ?_, fun f0 fs0 h => ?_⟩
            · rw [beff, ite_eq_right]
              · exact hr
              · intro h; subst h; rw [hrp] at hr; cases hr; rw [hbr] at hb; cases hb
            · rw [beff] at hr; split at hr
              · rename_i h; subst h; cases hr; exact ⟨rp, hrp, rfl⟩
              · exact ⟨r', hr, rfl⟩
            · rw [hf] at h; cases h
              exact ⟨f', b1, b2, b3, b4, b5, fun x hx => hx.imp (by rw [b6]; exact id) (fun h => (b7 x).mpr (.inl h))⟩
          have hpend : ∀ x, (∃ q ∈ st.frames, x ∈ q.roots ∨ x ∈ q.nested) → ∃ q ∈ b.frames, x ∈ q.roots ∨ x ∈ q.nested := by
            rintro x ⟨q, k1, k2⟩
            rw [hf] at k1
            rcases List.mem_cons.mp k1 with k1 | k1
            · subst k1; exact ⟨f', by simp [b1], k2.imp (by rw [b6]; exact id) (fun h => (b7 x).mpr (.inl h))⟩
            · exact ⟨q, by simp [b1, k1], k2⟩
          have hbase : ∀ x, Base Non st x → Base Non b x := by
            intro x h
            rcases h with k | k | k | ⟨q, k1, q0, k2, k3⟩ | ⟨k1, k2, k3⟩
            · exact k.elim
            · exact .inr (.inl (rl.sh.ex.mpr k))
            · exact .inr (.inr (.inl (hpend x k)))
            · rw [hf] at k1; rw [← bshp] at k3
              rcases List.mem_cons.mp k1 with k1 | k1
              · subst k1; exact .inr (.inr (.inr (.inl ⟨f', by simp [b1], q0, by rw [b3]; exact k2, k3⟩)))
              · exact .inr (.inr (.inr (.inl ⟨q, by simp [b1, k1], q0, k2, k3⟩)))
            · exact .inr (.inr (.inr (.inr ⟨by rw [bshp]; exact k1, rl.nc x k2, by unfold InQ InU at *; rw [bs, rl.unproc]; exact k3⟩)))
          have hdue : ∀ x, Open st.shp x → Due Non st x → Due (· = p) b x := fun x o h =>
            h.mono bshp (fun q _ => rl.nc q) (fun y _ hb => .base ((hbase y hb).imp (fun h => h.elim) id)) o
          have hda : Open st.shp a → Due (· = p) b a := by
            intro o
            by_cases hk : ra.k = .root
            · exact hdue a o (hrt ⟨_, shp_some hra, hk⟩ ⟨_, p, shp_some hra, hp⟩)
            · obtain ⟨s, m1, m2⟩ := o.live
              rw [shp_some hra] at m1; cases m1
              rcases i.tree.att (shp_some hra) m2 hk hp with k | ⟨q, k1, k2⟩ | k
              · exact .down (by rw [bshp]; exact k) (.base (.inl rfl)) (fun _ => (hnc p).mpr (.inr rfl))
              · exact hdue a o (.base (.inr (.inl ⟨q, k1, hHF q k1, by rw [k2]; exact .refl⟩)))
              · exact k.elim
          have cb : Cov (· = p) Non b := by
            intro x hx o hn
            rw [bshp] at o ⊢
            rcases (hnc x).mp hn with h | h
            · refine (i.cov x hx o h).imp (fun k => k.mono bshp (fun q _ => rl.nc q) (fun y oy hb => ?_) o) (fun ⟨k1, k2⟩ => ⟨k1, ?_⟩)
              · rcases hb with k | k
                · subst k; exact hda oy
                · exact .base ((hbase y (.inr k)).imp (fun h => h.elim) id)
              · rcases k2 with k | ⟨q, k1, k2⟩
                · exact .inl (by unfold InQ InU at *; rw [bs, rl.unproc]; exact k)
                · rw [hf] at k1
                  rcases List.mem_cons.mp k1 with k1 | k1
                  · subst k1; exact .inr ⟨f', by simp [b1], by rw [b4, b5]; exact k2⟩
                  · exact .inr ⟨q, by simp [b1, k1], k2⟩
            · exact .inl (.base (.inl h))
          have ib : Inv g.x Non (· = p) Non b := by
            refine ⟨rl.sh.tree i.tree, rl.bat i.bat (fun hc => by rw [bs]; exact (i.bat.u1 hc).1) hne (fun q hq x hx => ?_), rl.vl i.vl, cb⟩
            rw [b1] at hq
            rcases List.mem_cons.mp hq with hq | hq
            · subst hq
              rcases hx with hx | hx
              · rw [b6] at hx; exact (i.bat.u8 f (by simp [hf])).2 x (.inl hx)
              · rcases (b7 x).mp hx with hx | ⟨hx, hx', _⟩
                · exact (i.bat.u8 f (by simp [hf])).2 x (.inr hx)
                · rw [hx]; exact ⟨_, hsp, hx'⟩
            · exact (i.bat.u8 q (by simp [hf, hq])).2 x hx
          obtain ⟨j1, j2, j3, j4⟩ := climb_inv n p b (by omega) ⟨_, by rw [beff, ite_eq_left rfl]⟩ ((rl.cn (T := Non)).hf hHF) (by simp [b1]) ib (by
            rw [bshp]
            rintro ⟨s, k1, k2⟩ ⟨s', q, k3, k4⟩
            rw [hsp] at k1 k3; cases k1; cases k3
            exact .base (.inr (.inr (.inl ⟨f', by simp [b1], .inr ((b7 p).mpr (.inr ⟨rfl, k2, by rw [show rp.parent = some q from k4]; rfl⟩))⟩))))
          exact ⟨j1, rl.trans j2, j3.trans bs, j4⟩
      · rename_i hbr
        have hbr' : ¬ Br st.shp p := by rintro ⟨s, k1, k2⟩; rw [hsp] at k1; cases k1; exact hbr k2
        exact climb_inv n p st (by omega) ⟨rp, hrp⟩ hHF hne ⟨i.tree, i.bat, i.vl, i.cov.cut (fun o => by
          rcases up p (· = p) hp (fun q _ hk _ => .down hk (.base (.inl rfl)) (fun h => absurd h hbr')) o with k | k
          · exact k
          · exact k.mono rfl (fun _ _ h => h) (fun y _ hb => .base (hb.imp (fun h => h.elim) id)) o)⟩ (by
            rintro ⟨s, k1, k2⟩ _; rw [hsp] at k1; cases k1
            exact absurd ⟨_, hsp, by show rp.k.br = true; rw [show rp.k = .root from k2]; rfl⟩ hbr')

theorem nsB_iff {st : TS V X R} {x : Nat} : st.nc x = true ↔ NS st x := by
  unfold TS.nc NS; cases st.effs x <;> simp

/-- An exception leaves no mark on a branch or root effect (step 3.b of sec-flushbatch). -/
theorem NS.nc {st : TS V X R} {x : Nat} (h : NS st x) (hb : Br st.shp x) : NC st x := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨s, h3, h4⟩ := hb
  rw [shp_some h1] at h3; cases h3
  exact ⟨r, h1, by rw [← status_br h4]; exact h2⟩

/-- ResolveRoots (sec-resolveroots) empties [[Scheduled]] and loses no effect. -/
theorem resolveL_inv : ∀ (es : List Nat) (st : TS V X R), st.sched = es → HF st → st.frames ≠ [] → Inv g.x Non Non Non st →
    Inv g.x Non Non Non (resolveL es st) ∧ Rl st (resolveL es st) ∧ (resolveL es st).sched = [] ∧ (resolveL es st).frames ≠ []
  | [], st, hs, _, hne, i => ⟨i, .refl _, hs, hne⟩
  | e :: es, st, hs, hHF, hne, i => by
    unfold resolveL; dsimp only
    have rl : Rl st { st with sched := es } := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .refl _, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h _ => h, fun _ r h => ⟨r, h, rfl⟩, fun f _ h => ⟨f, h, rfl, rfl, rfl, rfl, fun _ h => h⟩⟩
    have hcn : st.cur ≠ none := fun h => by have := (i.bat.u1 h).1; rw [hs] at this; cases this
    have b0 : Bat { st with sched := es } := rl.bat i.bat (fun h => absurd h hcn) hne (fun q hq x hx => (i.bat.u8 q hq).2 x hx)
    have hInQ : ∀ x, InQ st x → InQ { st with sched := es } x ∨ x = e := by
      rintro x (h | h)
      · rw [hs] at h; rcases List.mem_cons.mp h with h | h
        · exact .inr h
        · exact .inl (.inl h)
      · exact .inl (.inr h)
    have cov : ∀ A : Nat → Prop, (Open st.shp e → NC st e → A e) → Cov A Non { st with sched := es } := by
      intro A hA x hx o hn
      have hbase : ∀ y, Open st.shp y → Base Non st y → Due A { st with sched := es } y := by
        intro y oy hb
        rcases hb with k | k | k | k | ⟨k1, k2, k3⟩
        · exact k.elim
        · exact .base (.inr (.inl k))
        · exact .base (.inr (.inr (.inl k)))
        · exact .base (.inr (.inr (.inr (.inl k))))
        · rcases hInQ y k3 with k | k
          · exact .base (.inr (.inr (.inr (.inr ⟨k1, k2, k⟩))))
          · subst k; exact .base (.inl (hA oy k2))
      rcases i.cov x hx o hn with k | ⟨k1, k2⟩
      · exact .inl (k.mono (a := st) (b := { st with sched := es }) rfl (fun _ _ h => h) hbase o)
      · rcases k2 with k | k
        · rcases hInQ x k with k | k
          · exact .inr ⟨k1, .inl k⟩
          · subst k; exact .inl (.base (.inl (hA o hn)))
        · exact .inr ⟨k1, .inr k⟩
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨r, hr, _⟩ := liveB_iff.mp hc.1
      have hr : st.effs e = some r := hr
      obtain ⟨j1, j2, j3, j4⟩ := climb_inv (g := g) (e + 1) e { st with sched := es } (by omega) ⟨r, hr⟩ hHF hne
        ⟨rl.sh.tree i.tree, b0, rl.vl i.vl, cov _ (fun _ _ => rfl)⟩ (fun hrt _ => by
          obtain ⟨r', hr', hd⟩ := liveB_iff.mp hc.1
          have hr' : st.effs e = some r' := hr'
          have hrt' : Rt st.shp e := hrt
          obtain ⟨s, k1, k2⟩ := hrt
          have o : Open st.shp e := .root k1 (by have := Option.some.inj (k1.symm.trans (shp_some (st := { st with sched := es }) hr')); rw [this]; exact hd) k2
          rcases i.cov e id o ((nsB_iff.mp hc.2 : NS st e).nc ⟨s, k1, by rw [k2]; rfl⟩) with k | ⟨k, _⟩
          · rcases k.root i.tree hrt' with k | k
            · exact k.elim
            · exact .base (.inr (.inr (.inl k)))
          · exact absurd ⟨s, k1, by rw [k2]; rfl⟩ k)
      obtain ⟨l1, l2, l3, l4⟩ := resolveL_inv es _ j3 (((rl.trans j2).cn (T := Non)).hf hHF) j4 j1
      exact ⟨l1, (rl.trans j2).trans l2, l3, l4⟩
    · rename_i hc
      obtain ⟨l1, l2, l3, l4⟩ := resolveL_inv es { st with sched := es } rfl hHF hne ⟨rl.sh.tree i.tree, b0, rl.vl i.vl, cov Non (fun o hn => by
        obtain ⟨s, k1, k2⟩ := o.live
        obtain ⟨r, k3, rfl⟩ := shp_inv k1
        apply hc
        simp only [Bool.and_eq_true]
        exact ⟨liveB_iff.mpr ⟨r, k3, k2⟩, nsB_iff.mpr hn.ns⟩)⟩
      exact ⟨l1, rl.trans l2, l3, l4⟩

/-! ### The end of ProcessBatch -/

/-- Step 5.d of ProcessBatch (sec-processbatch). -/
theorem recollect_inv {T : Nat → Prop} {st : TS V X R} {f : Pf} {fs : List Pf} (hf : st.frames = f :: fs) (i : Inv g.x Non Non Non st) :
    Inv g.x Non Non Non (recollect st) ∧ Cn T st (recollect st) ∧ ∃ f', (recollect st).frames = f' :: fs ∧ f'.b = f.b ∧ f'.todo = f.todo ∧ f'.roots = f.roots ∧ f'.nested = f.nested := by
  unfold recollect; rw [hf]; dsimp only
  split
  · rename_i hc
    obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := i.bat
    rw [hf] at u3 u4 u8
    refine ⟨⟨⟨i.tree.1, i.tree.2, i.tree.3, i.tree.4, i.tree.5, i.tree.6, i.tree.7, i.tree.8, i.tree.9⟩, ⟨fun h => ?_, u2, fun q hq => ?_, fun q hq => ?_, u6, u7, fun q hq => ?_⟩, ⟨i.vl.1, i.vl.2, ⟨i.vl.3.1, i.vl.3.2⟩, i.vl.4⟩, ?_⟩,
      ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ s h => ⟨s, h, rfl, fun _ => rfl⟩, fun _ _ _ h => h⟩, _, rfl, rfl, rfl, rfl, rfl⟩
    · have h : st.cur = none := h; rw [h] at hc; cases hc.1
    · rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact u3 f (by simp)
      · exact u3 q (by simp [hq])
    · rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact u4 f (by simp)
      · exact u4 q (by simp [hq])
    · rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact u8 f (by simp)
      · exact u8 q (by simp [hq])
    · refine i.cov.grow rfl (fun _ => Iff.rfl) rfl (Nat.le_refl _) (fun x h => h.imp (List.mem_append_left _) id) (fun x ⟨q, k1, k2⟩ => ?_) (fun x ⟨q, k1, k2⟩ => ?_) (fun x _ hQ => ?_) (fun _ => id)
      · rw [hf] at k1
        rcases List.mem_cons.mp k1 with k1 | k1
        · subst k1; exact ⟨_, List.mem_cons_self .., k2⟩
        · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
      · rw [hf] at k1
        rcases List.mem_cons.mp k1 with k1 | k1
        · subst k1; exact ⟨_, List.mem_cons_self .., k2⟩
        · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
      · rcases hQ with h | ⟨q, k1, k2⟩
        · exact .inl (h.imp (List.mem_append_left _) id)
        · rw [hf] at k1
          rcases List.mem_cons.mp k1 with k1 | k1
          · subst k1
            rcases k2 with k2 | k2
            · exact .inl (.inl (List.mem_append_right _ k2))
            · exact .inr ⟨_, List.mem_cons_self .., .inr k2⟩
          · exact .inr ⟨q, List.mem_cons_of_mem _ k1, k2⟩
  · exact ⟨i, .refl _ _, f, hf, rfl, rfl, rfl, rfl⟩

/-- Steps 6 and 7 of ProcessBatch (sec-processbatch): the updates that the traversal collected are scheduled. -/
theorem commitB_inv {T : Nat → Prop} {st : TS V X R} {f : Pf} {fs : List Pf} (hf : st.frames = f :: fs) (hend : st.cur ≠ some f.b ∨ st.sched = []) (i : Inv g.x Non Non Non st) :
    Inv g.x Non Non Non (commitB st) ∧ Cn T st (commitB st) ∧ (commitB st).coll = false ∧
      ∃ f', (commitB st).frames = f' :: fs ∧ f'.todo = f.todo ∧ f'.roots = f.roots ∧ f'.nested = f.nested ∧ f'.ups = [] := by
  unfold commitB; rw [hf]; dsimp only
  generalize hs1 : ({ st with cur := if st.cur = some f.b then none else st.cur, coll := false, frames := { f with ups := [] } :: fs } : TS V X R) = s1
  have i1 : Inv g.x Non Non (· ∈ f.ups) s1 := by
    obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := i.bat
    rw [hf] at u3 u4 u8
    have hup : st.cur = some f.b → st.unproc = [] := fun h => u2 (u3 f (by simp) h)
    rw [← hs1]
    refine ⟨⟨i.tree.1, i.tree.2, i.tree.3, i.tree.4, i.tree.5, i.tree.6, i.tree.7, i.tree.8, i.tree.9⟩, ⟨fun h => ?_, fun h => ?_, fun q hq h => ?_, fun q hq => ?_, fun v h => ?_, u7, fun q hq => ?_⟩, ⟨i.vl.1, i.vl.2, ⟨i.vl.3.1, i.vl.3.2⟩, i.vl.4⟩, ?_⟩
    · dsimp only at h ⊢; split at h
      · rename_i hc; exact ⟨hend.resolve_left (fun h => h hc), hup hc⟩
      · exact u1 h
    · dsimp only at h ⊢; split at h
      · rename_i hc; exact hup hc
      · exact u2 h
    · dsimp only at h ⊢; split at h
      · cases h
      · rename_i hc; rw [ite_eq_right hc]
        rcases List.mem_cons.mp hq with hq | hq
        · subst hq; exact u3 f (by simp) h
        · exact u3 q (by simp [hq]) h
    · rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact u4 f (by simp)
      · exact u4 q (by simp [hq])
    · dsimp only at h; split at h
      · cases h
      · exact u6 v h
    · rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact ⟨fun x h => (by cases h), (u8 f (by simp)).2⟩
      · exact u8 q (by simp [hq])
    · refine i.cov.grow rfl (fun _ => Iff.rfl) rfl (Nat.le_refl _) (fun x h => h) (fun x ⟨q, k1, k2⟩ => ?_) (fun x ⟨q, k1, k2⟩ => ?_) (fun x hx hQ => ?_) (fun _ h => h.elim)
      · rw [hf] at k1
        rcases List.mem_cons.mp k1 with k1 | k1
        · subst k1; exact ⟨_, List.mem_cons_self .., k2⟩
        · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
      · rw [hf] at k1
        rcases List.mem_cons.mp k1 with k1 | k1
        · subst k1; exact ⟨_, List.mem_cons_self .., k2⟩
        · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
      · refine hQ.imp id (fun ⟨q, k1, k2⟩ => ?_)
        rw [hf] at k1
        rcases List.mem_cons.mp k1 with k1 | k1
        · subst k1; exact ⟨_, List.mem_cons_self .., k2.imp id (fun h => absurd h hx)⟩
        · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
  have c1 : Cn T st s1 := by rw [← hs1]; exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ s h => ⟨s, h, rfl, fun _ => rfl⟩, fun _ _ _ h => h⟩
  have hcoll : s1.coll = false := by rw [← hs1]
  have hfr : s1.frames = { f with ups := [] } :: fs := by rw [← hs1]
  have hNonR : ∀ x ∈ f.ups, NonR s1.shp x := fun x hx => by rw [← hs1]; exact (i.bat.u8 f (by simp [hf])).1 x hx
  split
  · rename_i he
    exact ⟨i1.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun x _ _ h => by rw [he] at h; cases h), c1, hcoll, _, hfr, rfl, rfl, rfl, rfl⟩
  · -- the updates are scheduled
    have ue := ensure_up s1 T
    have ve : UpV g.x T s1 (ensure s1) := .of' i1.vl ue (d_eq s1).1 (by unfold ensure; split <;> exact .refl _)
    have key : ∀ (l : List Nat) (a : TS V X R), Vl g.x a → (∀ x ∈ l, NonR a.shp x) →
        UpV g.x T a (l.foldl (fun s e => if s.nc e then scheduleE e .maybe s else s) a) ∧
          ∀ x ∈ l, NC a x → InQ (l.foldl (fun s e => if s.nc e then scheduleE e .maybe s else s) a) x := by
      intro l; induction l with
      | nil => exact fun a h _ => ⟨.refl h, fun x hx => by cases hx⟩
      | cons y l ih =>
        intro a h hl
        rw [List.foldl_cons]
        by_cases hy : a.nc y = true
        · rw [ite_eq_left hy]
          have hyn := nsB_iff.mp hy
          obtain ⟨u, q⟩ := scheduleE_upv (g := g) (T := T) y .maybe h (by simp) (hl y (by simp)) (fun hq => .inl (fun r hr => by
            cases hb : r.k.br with
            | true => rfl
            | false => obtain ⟨q, k1, k2⟩ := hyn; rw [hr] at k1; cases k1; exact absurd (hq r hr hb).1 k2))
          obtain ⟨u2, q2⟩ := ih _ u.vl (fun x hx => by rw [u.up.sh.shp]; exact hl x (by simp [hx]))
          refine ⟨u.trans u2, fun x hx hn => ?_⟩
          rcases List.mem_cons.mp hx with hx | hx
          · subst hx; exact q.imp (u2.up.sq x) (u2.up.uq x)
          · exact q2 x hx (u.up.nc x hn)
        · rw [ite_eq_right hy]
          obtain ⟨u2, q2⟩ := ih a h (fun x hx => hl x (by simp [hx]))
          refine ⟨u2, fun x hx hn => ?_⟩
          rcases List.mem_cons.mp hx with hx | hx
          · subst hx; exact absurd (nsB_iff.mpr hn.ns) hy
          · exact q2 x hx hn
    obtain ⟨u2, q2⟩ := key f.ups (ensure s1) ve.vl (fun x hx => by rw [ue.sh.shp]; exact hNonR x hx)
    have u := ve.trans u2
    have hin : ∀ x ∈ f.ups, NC s1 x → InQ (f.ups.foldl (fun s e => if s.nc e then scheduleE e .maybe s else s) (ensure s1)) x := fun x hx hn => q2 x hx (ue.nc x hn)
    generalize f.ups.foldl _ (ensure s1) = b at u hin ⊢
    have i2 := u.inv i1
    refine ⟨⟨i2.tree, i2.bat, i2.vl, fun x hx o hn => ?_⟩, c1.trans u.up.ctx.cn, u.up.coll.trans hcoll, ?_⟩
    · by_cases hxu : x ∈ f.ups
      · rcases u.up.new' (A := Non) hn with h | h
        · exact due_or_que (hin x hxu h) hn (by rw [u.up.sh.shp]; exact hNonR x hxu)
        · exact h
      · exact i2.cov x hxu o hn
    · have := u.up.fx; unfold Fx at this; rw [hfr] at this
      obtain ⟨f', k1, _, k3, k4, k5, _, _, k8⟩ := this
      exact ⟨f', k1, k3, k4, k5, k8 hcoll⟩

/-- A user effect is taken from the list of RunUserEffects. -/
theorem popE_inv {T : Nat → Prop} {st : TS V X R} {f : Pf} {fs : List Pf} {e : Nat} {es : List Nat} (hf : st.frames = f :: fs) (he : f.effs = e :: es) (i : Inv g.x Non Non Non st) :
    Inv g.x Non Non (· = e) { st with frames := { f with effs := es } :: fs } ∧ Cn T st { st with frames := { f with effs := es } :: fs } := by
  obtain ⟨n1, n2, n3, n4⟩ := setF_rest (T := T) (F := { f with effs := es } :: fs) i.tree i.bat i.vl (fun q hq => by
    rcases List.mem_cons.mp hq with hq | hq
    · subst hq; exact ⟨f, by simp [hf], rfl, fun _ h => h, fun _ h => h⟩
    · exact ⟨q, by simp [hf, hq], rfl, fun _ h => h, fun _ h => h⟩)
  refine ⟨⟨n1, n2, n3, i.cov.grow rfl (fun _ => Iff.rfl) rfl (Nat.le_refl _) (fun x h => h) (fun x ⟨q, k1, k2⟩ => ?_) (fun x ⟨q, k1, k2⟩ => ?_) (fun x hx hQ => ?_) (fun _ h => h.elim)⟩, n4⟩
  · rw [hf] at k1
    rcases List.mem_cons.mp k1 with k1 | k1
    · subst k1; exact ⟨_, List.mem_cons_self .., k2⟩
    · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
  · rw [hf] at k1
    rcases List.mem_cons.mp k1 with k1 | k1
    · subst k1; exact ⟨_, List.mem_cons_self .., k2⟩
    · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
  · refine hQ.imp id (fun ⟨q, k1, k2⟩ => ?_)
    rw [hf] at k1
    rcases List.mem_cons.mp k1 with k1 | k1
    · subst k1
      refine ⟨_, List.mem_cons_self .., k2.imp (fun h => ?_) id⟩
      rw [he] at h; exact (List.mem_cons.mp h).resolve_left hx
    · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩

/-- A ProcessBatch whose lists are empty ends. -/
theorem tail_inv {T : Nat → Prop} {st : TS V X R} {f : Pf} {fs : List Pf} (hf : st.frames = f :: fs) (h1 : f.effs = []) (h2 : f.ups = []) (h3 : f.roots = []) (h4 : f.nested = [])
    (h5 : f.todo = []) (i : Inv g.x Non Non Non st) : Inv g.x Non Non Non { st with frames := fs } ∧ Cn T st { st with frames := fs } := by
  obtain ⟨n1, n2, n3, n4⟩ := setF_rest (T := T) (F := fs) i.tree i.bat i.vl (fun q hq => ⟨q, by simp [hf, hq], rfl, fun _ h => h, fun _ h => h⟩)
  refine ⟨⟨n1, n2, n3, i.cov.grow rfl (fun _ => Iff.rfl) rfl (Nat.le_refl _) (fun x h => h) (fun x ⟨q, k1, k2⟩ => ?_) (fun x ⟨q, k1, k2⟩ => ?_) (fun x _ hQ => ?_) (fun _ => id)⟩, n4⟩
  · rw [hf] at k1
    rcases List.mem_cons.mp k1 with k1 | k1
    · subst k1; rw [h3, h4] at k2; rcases k2 with k | k <;> cases k
    · exact ⟨q, k1, k2⟩
  · rw [hf] at k1
    rcases List.mem_cons.mp k1 with k1 | k1
    · subst k1; rw [h5] at k2; obtain ⟨_, k, _⟩ := k2; cases k
    · exact ⟨q, k1, k2⟩
  · refine hQ.imp id (fun ⟨q, k1, k2⟩ => ?_)
    rw [hf] at k1
    rcases List.mem_cons.mp k1 with k1 | k1
    · subst k1; rw [h1, h2] at k2; rcases k2 with k | k <;> cases k
    · exact ⟨q, k1, k2⟩

end

end SvelteReactivity.Pkg07Reactivity13
