/-
  Annex D.1, package 07-reactivity-13: every task of the machine keeps the invariant, unless an exception propagates; a flush
  that returns has no batch left.

  Clause references: sec-createeffect, sec-runeffect, sec-updatereaction, sec-destroyeffect, sec-flush, sec-flushbatch,
  sec-processbatch, sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.Pkg07Reactivity13Walk

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)

variable {V X R : Type}

theorem Ctx.weak {T T' : Nat → Prop} {a b : TS V X R} (h : Ctx T a b) (ht : ∀ x, T x → T' x) : Ctx T' a b :=
  { h with fq := fun c hc => h.fq c (fun k => hc (ht c k)) }

/-- An effect whose first run is not in progress is not one that `Ctx` speaks about. -/
theorem Ctx.drop {e : Nat} {a b : TS V X R} (h : Ctx (· = e) a b) (he : ∀ q ∈ a.fresh, q.1 ≠ e) : Ctx Non a b :=
  { h with fq := fun c _ ⟨q, h1, h2⟩ => h.fq c (fun hc => he q h1 (h2.trans hc)) ⟨q, h1, h2⟩ }

/-- The innermost ProcessBatch has no root effect left and an empty position. -/
def Emp (f : Pf) : Prop := f.todo = [] ∧ f.roots = [] ∧ f.nested = []

theorem Fx.head {a b : TS V X R} (h : Fx a b) {f : Pf} {fs : List Pf} (hf : a.frames = f :: fs) :
    ∃ f', b.frames = f' :: fs ∧ f'.b = f.b ∧ f'.todo = f.todo ∧ f'.roots = f.roots ∧ f'.nested = f.nested ∧ (a.coll = false → f'.ups = f.ups) := by
  unfold Fx at h; rw [hf] at h
  obtain ⟨f', h1, h2, h3, h4, h5, _, _, h8⟩ := h
  exact ⟨f', h1, h2, h3, h4, h5, h8⟩

section
variable [Inhabited V] [DecidableEq V] [Keep V X] (g : G V X R)

/-- What a task needs. -/
def PreI : T V X → TS V X R → Prop
  | .runE e, st => Inv g.x Non Non (· = e) st ∧ ∀ q ∈ st.fresh, q.1 ≠ e
  | .exec _, st => Inv g.x Non Non Non st ∧ ∃ e l, stkE st = e :: l
  | .spawn par _, st => Inv g.x Non Non Non st ∧ ∀ p, par = some p → p < st.next
  | .fsync, st => Inv g.x Non Non Non st
  | .flush, st => Inv g.x Non Non Non st ∧ HF st
  | .loop, st => Inv g.x Non Non Non st ∧ HF st ∧ ∃ f fs, st.frames = f :: fs ∧ Emp f
  | .evals _, st => Inv g.x Non Non Non st
  | .trav, st | .trav1, st => Inv g.x Non Non Non st ∧ HF st
  | .visit c, st => Inv g.x Non Non Non st ∧ HF st ∧ ∃ f fs p seen rest, st.frames = f :: fs ∧ f.todo = (p, seen) :: rest ∧ ∃ q, st.shp p = some q ∧ c ∈ q.kids
  | .users, st | .users1, st => Inv g.x Non Non Non st ∧ HF st ∧ st.coll = false ∧ ∃ f fs, st.frames = f :: fs ∧ Emp f ∧ f.ups = []
  | .destroyE _, _ | .kill _, _ => False

/-- What a task gives. -/
def PostI : T V X → TS V X R → TS V X R → Prop
  | .runE _, a, b | .spawn _ _, a, b | .evals _, a, b => Inv g.x Non Non Non b ∧ Ctx Non a b
  | .fsync, a, b => Inv g.x Non Non Non b ∧ Ctx Non a b ∧ b.cur = none
  | .exec _, a, b => Inv g.x Non Non Non b ∧ ∀ e l, stkE a = e :: l → Ctx (· = e) a b ∧ ((∃ q ∈ a.fresh, q.1 = e) → Fq a e → ¬ Br a.shp e → NC b e → InQ b e)
  | .flush, a, b => Inv g.x Non Non Non b ∧ Cn Non a b ∧ b.frames = a.frames ∧ (a.coll = false → b.coll = false) ∧ b.cur = none
  | .loop, a, b => Inv g.x Non Non Non b ∧ Cn Non a b ∧ ∀ f fs, a.frames = f :: fs → ∃ f', b.frames = f' :: fs ∧ f'.b = f.b ∧ Emp f' ∧ (b.cur ≠ some f'.b ∨ b.sched = [])
  | .trav, a, b | .trav1, a, b => Inv g.x Non Non Non b ∧ Cn Non a b ∧ ∀ f fs, a.frames = f :: fs → ∃ f', b.frames = f' :: fs ∧ f'.b = f.b ∧ Emp f'
  | .visit _, a, b => Inv g.x Non Non Non b ∧ Cn Non a b ∧ ∀ f fs, a.frames = f :: fs → ∃ f', b.frames = f' :: fs ∧ f'.b = f.b
  | .users, a, b | .users1, a, b => Inv g.x Non Non Non b ∧ Cn Non a b ∧ b.coll = false ∧ ∀ f fs, a.frames = f :: fs → ∃ f', b.frames = f' :: fs ∧ Emp f' ∧ f'.ups = [] ∧ f'.effs = []
  | .destroyE _, _, _ | .kill _, _, _ => True

variable {g}

theorem act_inv {E A H : Nat → Prop} {o : Option Nat} {st : TS V X R} (ho : ∀ a, o = some a → a < st.next) (i : Inv g.x E A H st) :
    Inv g.x E A H { st with act := o } ∧ Ctx Non st { st with act := o } :=
  ⟨⟨⟨i.tree.1, i.tree.2, i.tree.3, i.tree.4, i.tree.5, i.tree.6, i.tree.7, ho, i.tree.9⟩, ⟨i.bat.1, i.bat.2, i.bat.3, i.bat.4, i.bat.5, i.bat.6, i.bat.7⟩,
    ⟨i.vl.1, i.vl.2, ⟨i.vl.3.1, i.vl.3.2⟩, i.vl.4⟩, i.cov.grow rfl (fun _ => Iff.rfl) rfl (Nat.le_refl _) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ => id)⟩,
    ⟨.same rfl, id, rfl, Nat.le_refl _, Nat.le_refl _, fun _ s h => ⟨s, h, rfl, fun _ => rfl⟩, fun _ _ _ h => h⟩⟩

/-- An elementary step before the rest of a function. -/
theorem exec_pre {p p' : P V X} {a a' b : TS V X R} (t : Tree Non a) (c : Ctx Non a a') (hs : stkE a' = stkE a) (h : PostI g (.exec p') a' b) : PostI g (.exec p) a b := by
  obtain ⟨i, h⟩ := h
  refine ⟨i, fun e l he => ?_⟩
  obtain ⟨c2, h2⟩ := h e l (hs.trans he)
  refine ⟨(c.weak (fun _ h => h.elim)).trans c2, fun hq hf hb => h2 (by rw [c.fresh]; exact hq) (c.fq e id hq hf) (fun hb' => hb ?_)⟩
  obtain ⟨s', k1, k2⟩ := hb'
  have : ∃ f ∈ a.stk, f.e = e := by
    have : e ∈ stkE a := by rw [he]; simp
    unfold stkE at this; simpa using this
  obtain ⟨f, m1, m2⟩ := this
  obtain ⟨s, m3⟩ := (t.lt e).mpr (m2 ▸ (t.sact f m1).1)
  obtain ⟨s2, m4, m5, _⟩ := c.ki e s m3
  rw [k1] at m4; cases m4
  exact ⟨s, m3, by rw [← m5]; exact k2⟩

theorem abrupt_exc (st : TS V X R) : (abrupt st).exc = true := by unfold abrupt; split <;> rfl

/-- Step 5.a of FlushSync: FlushCount grows. -/
theorem nfl_inv {st : TS V X R} (i : Inv g.x Non Non Non st) :
    Inv g.x Non Non Non { st with nfl := st.nfl + 1 } ∧ Cn Non st { st with nfl := st.nfl + 1 } ∧ HF { st with nfl := st.nfl + 1 } :=
  ⟨⟨⟨i.tree.1, i.tree.2, i.tree.3, i.tree.4, i.tree.5, i.tree.6, fun q hq => ⟨Nat.le_succ_of_le (i.tree.7 q hq).1, (i.tree.7 q hq).2⟩, i.tree.8, i.tree.9⟩,
      ⟨i.bat.1, i.bat.2, i.bat.3, i.bat.4, i.bat.5, i.bat.6, i.bat.7⟩,
      ⟨i.vl.1, i.vl.2, ⟨i.vl.3.1, i.vl.3.2⟩, i.vl.4⟩, i.cov.grow rfl (fun _ => Iff.rfl) rfl (Nat.le_succ _) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ => id)⟩,
    ⟨rfl, Nat.le_succ _, Nat.le_refl _, fun _ s h => ⟨s, h, rfl, fun _ => rfl⟩, fun _ _ _ h => h⟩, fun q hq => Nat.lt_succ_of_le (i.tree.7 q hq).1⟩

/-- The end of FlushSync (sec-flush). -/
theorem fend_inv {v : Option Nat} {st : TS V X R} (hc : st.cur = none) (i : Inv g.x Non Non Non st) :
    Inv g.x Non Non Non { st with view := v, proc := none, coll := false } :=
  ⟨⟨i.tree.1, i.tree.2, i.tree.3, i.tree.4, i.tree.5, i.tree.6, i.tree.7, i.tree.8, i.tree.9⟩,
    ⟨i.bat.1, fun _ => (i.bat.1 hc).2, fun f _ h => (by have h : st.cur = some f.b := h; rw [hc] at h; cases h), i.bat.4, i.bat.5, i.bat.6, i.bat.7⟩,
    ⟨i.vl.1, i.vl.2, ⟨i.vl.3.1, i.vl.3.2⟩, i.vl.4⟩, i.cov.grow rfl (fun _ => Iff.rfl) rfl (Nat.le_refl _) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ => id)⟩

/-- Step 5.a of CreateEffect (sec-createeffect): the first run of the new effect `c` is in progress. -/
theorem fresh_inv {H : Nat → Prop} {c : Nat} {s : Shp} {st : TS V X R} (hc : st.shp c = some s) (h1 : s.k ≠ .root) (h2 : s.k ≠ .user) (h3 : ∀ p s, st.shp p = some s → c ∉ s.kids)
    (i : Inv g.x (· = c) Non H st) : Inv g.x Non Non H { st with fresh := (c, st.nfl) :: st.fresh } := by
  refine ⟨⟨i.tree.1, i.tree.2, i.tree.3, i.tree.4, fun k1 k2 k3 k4 => ?_, i.tree.6, fun q hq => ?_, i.tree.8, i.tree.9⟩, ⟨i.bat.1, i.bat.2, i.bat.3, i.bat.4, i.bat.5, i.bat.6, i.bat.7⟩,
    ⟨i.vl.1, i.vl.2, ⟨i.vl.3.1, i.vl.3.2⟩, i.vl.4⟩, fun x hx o hn => ?_⟩
  · rcases i.tree.5 k1 k2 k3 k4 with k | ⟨q, k, k'⟩ | k
    · exact .inl k
    · exact .inr (.inl ⟨q, List.mem_cons_of_mem _ k, k'⟩)
    · exact .inr (.inl ⟨_, List.mem_cons_self .., k.symm⟩)
  · rcases List.mem_cons.mp hq with hq | hq
    · subst hq; exact ⟨Nat.le_refl _, ⟨s, hc, h1, h2⟩, h3⟩
    · exact i.tree.7 q hq
  · refine (i.cov x hx o hn).imp (fun h => h.mono (a := st) (b := { st with fresh := (c, st.nfl) :: st.fresh }) rfl (fun _ _ h => h) (fun y _ hb => .base ?_) o) id
    exact hb.imp id (Or.imp (fun ⟨q, k1, k2⟩ => ⟨q, List.mem_cons_of_mem _ k1, k2⟩) id)

/-- The new user effect is collected (step 3 of sec-createeffect). -/
theorem collect_inv {c : Nat} {s : Shp} {f : Pf} {fs : List Pf} {st : TS V X R} (hc : st.shp c = some s) (h1 : s.k.br = false) (hf : st.frames = f :: fs)
    (i : Inv g.x (· = c) Non (· = c) st) :
    Inv g.x (· = c) Non Non { st with frames := { f with effs := f.effs ++ [c] } :: fs } ∧ Ctx Non st { st with frames := { f with effs := f.effs ++ [c] } :: fs } := by
  obtain ⟨u1, u2, u3, u4, u6, u7, u8⟩ := i.bat
  rw [hf] at u3 u4 u8
  refine ⟨⟨⟨i.tree.1, i.tree.2, i.tree.3, i.tree.4, i.tree.5, i.tree.6, i.tree.7, i.tree.8, i.tree.9⟩, ⟨u1, u2, fun q hq => ?_, fun q hq => ?_, u6, u7, fun q hq => ?_⟩,
      ⟨i.vl.1, i.vl.2, ⟨i.vl.3.1, i.vl.3.2⟩, i.vl.4⟩, fun x hx o hn => ?_⟩,
    ⟨by unfold Fx; rw [hf]; exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ h => List.mem_append_left _ h, fun _ h => h, fun _ => rfl⟩, id, rfl, Nat.le_refl _, Nat.le_refl _, fun _ s h => ⟨s, h, rfl, fun _ => rfl⟩, fun _ _ _ h => h⟩⟩
  · rcases List.mem_cons.mp hq with hq | hq
    · subst hq; exact u3 f (by simp)
    · exact u3 q (by simp [hq])
  · rcases List.mem_cons.mp hq with hq | hq
    · subst hq; exact u4 f (by simp)
    · exact u4 q (by simp [hq])
  · rcases List.mem_cons.mp hq with hq | hq
    · subst hq; exact u8 f (by simp)
    · exact u8 q (by simp [hq])
  · by_cases hxc : x = c
    · subst hxc
      exact .inr ⟨fun ⟨s', k1, k2⟩ => (by have k1 : st.shp x = some s' := k1; rw [hc] at k1; cases k1; rw [h1] at k2; cases k2), .inr ⟨_, List.mem_cons_self .., .inl (List.mem_append_right _ (by simp))⟩⟩
    · have g1 : Cov Non (· = c) { st with frames := { f with effs := f.effs ++ [c] } :: fs } := by
        refine i.cov.grow rfl (fun _ => Iff.rfl) rfl (Nat.le_refl _) (fun _ h => h) (fun y ⟨q, k1, k2⟩ => ?_) (fun y ⟨q, k1, k2⟩ => ?_) (fun y _ hQ => ?_) (fun _ => id)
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
          · subst k1; exact ⟨_, List.mem_cons_self .., k2.imp (List.mem_append_left _) id⟩
          · exact ⟨q, List.mem_cons_of_mem _ k1, k2⟩
      exact g1 x hxc o hn

/-- CreateEffect (sec-createeffect), if the rest of a function keeps the invariant. -/
theorem spawn_inv {n : Nat} (ih : ∀ (p : P V X) (st : TS V X R), WF st → PreI g (.exec p) st → (go g n (.exec p) st).exc = false → PostI g (.exec p) st (go g n (.exec p) st))
    (par : Option Nat) (t : Nat) (st : TS V X R) (w : WF st) (i : Inv g.x Non Non Non st) (hp : ∀ p, par = some p → p < st.next)
    (hx : (go g (n + 1) (.spawn par t) st).exc = false) :
    Inv g.x Non Non Non (go g (n + 1) (.spawn par t) st) ∧ Ctx Non st (go g (n + 1) (.spawn par t) st) := by
  have hfr : ∀ a : TS V X R, Tree Non a → ∀ q ∈ a.fresh, q.1 < a.next := fun a ht q hq => by
    obtain ⟨_, ⟨s, h, _⟩, _⟩ := ht.frs q hq; exact (ht.lt _).mp ⟨s, h⟩
  unfold go at hx ⊢; dsimp only at hx ⊢
  split at hx
  · cases hx
  · rename_i hg0
    rw [ite_eq_right hg0]
    have hr0 : par = none → g.kind t = .root := by
      intro h; subst h; simpa using hg0
    split at hx
    · -- a user effect
      rename_i hk
      obtain ⟨i1, c1, ⟨s, s1, s2, s3, s4, s5⟩, hn, _⟩ := create_inv (T := Non) (t := t) hp hr0 i
      have hck : (create g par t st).fresh = st.fresh := rfl
      generalize create g par t st = a at i1 c1 s1 hn hck ⊢
      have hnR : s.k ≠ .root := by rw [s2, hk]; simp
      have hbr : s.k.br = false := by rw [s2, hk]; rfl
      have fin : ∀ b : TS V X R, Inv g.x (· = st.next) Non Non b → Ctx Non a b → Inv g.x Non Non Non (attach par st.next b) ∧ Ctx Non st (attach par st.next b) := by
        intro b i2 c2
        obtain ⟨s', k1, k2, k3⟩ := c2.ki _ s s1
        obtain ⟨i3, c3, _⟩ := attach_inv (T := Non) (E' := Non) (par := par) i2 k1 (fun _ => (k3 hnR).trans s3) (fun p h => Nat.lt_of_lt_of_le (hp p h) (Nat.le_trans c1.next c2.next))
          (fun q hq => Nat.ne_of_lt (hfr st i.tree q (by rw [← hck, ← c2.fresh]; exact hq))) (fun _ h => .inl h)
        exact ⟨i3, (c1.trans c2).trans c3⟩
      split
      · rename_i f fs _ hf
        obtain ⟨i2, c2⟩ := collect_inv s1 hbr hf i1
        exact fin _ i2 c2
      · obtain ⟨u, hq⟩ := scheduleE_upv (T := Non) st.next .dirty i1.vl (by simp) ⟨s, s1, hnR⟩ (fun hq => by
          obtain ⟨r, k1, k2⟩ := hn
          obtain ⟨r', k3, k4⟩ := shp_inv s1
          rw [k1] at k3; cases k3
          exact absurd (st_clean (hq r k1 (by rw [show r.k = s.k from congrArg Shp.k k4]; exact hbr)).1) k2)
        have i2 := u.inv i1
        refine fin _ ⟨i2.tree, i2.bat, i2.vl, fun x hx o hnx => ?_⟩ u.up.ctx
        by_cases hxc : x = st.next
        · subst hxc; exact due_or_que hq hnx (by rw [u.up.sh.shp]; exact ⟨s, s1, hnR⟩)
        · exact i2.cov x hxc o hnx
    · -- a root effect
      rename_i hk
      split at hx
      · rename_i he
        have wx := (go_good g (n + 1) (.spawn par t) st w trivial)
        exfalso
        have := (kill_inv g n).1
        have gd : ∀ a : TS V X R, WF a → a.exc = true → (go g n (.destroyE st.next) a).exc = true := fun a w h => (go_good g n (.destroyE st.next) a w trivial).exc h
        have w0 : WF (startRun st.next st.act (create g par t (ensure st))) := (startRun_ok st.next st.act _).2.2.1 (create_ok g par t ((ensure_step st).wf w)).2.2.1
        have := gd _ (go_good g n (.exec (g.prog t 0)) _ w0 trivial).wf he
        rw [hx] at this; cases this
      · rename_i he
        have he : (go g n (.exec (g.prog t 0)) (startRun st.next st.act (create g par t (ensure st)))).exc = false := by simpa using he
        rw [ite_eq_right (by rw [he]; simp)]
        have u0 := ensure_up st Non
        have hen : (ensure st).next = st.next := u0.sh.next
        have i0 : Inv g.x Non Non Non (ensure st) := (UpV.of' i.vl u0 (d_eq st).1 (by unfold ensure; split <;> exact .refl _)).inv i
        have w0 := (ensure_step st).wf w
        obtain ⟨i1, c1, ⟨s, s1, s2, s3, s4, s5⟩, hn, hkid⟩ := create_inv (T := Non) (t := t) (par := par) (st := ensure st) (by rw [hen]; exact hp) hr0 i0
        have w1 := (create_ok g par t w0).2.2.1
        rw [hen] at i1 s1 hn hkid
        have c1 := u0.ctx.trans c1
        generalize create g par t (ensure st) = a at i1 c1 s1 hn hkid w1 he ⊢
        have hroot : s.k = .root := s2.trans hk
        have i1 : Inv g.x Non Non (fun x => Non x ∨ x = st.next) a := i1.weak (fun x s' h1 _ h3 h4 => by
          have h4 : x = st.next := h4
          subst h4; rw [s1] at h1; cases h1; exact absurd hroot h3) (fun _ _ => id) (fun _ _ _ => .inr)
        obtain ⟨r, r1, r2⟩ := shp_inv s1
        obtain ⟨i2, c2, hs2⟩ := startRun_inv (T := Non) (a0 := st.act) r1 (fun x hx => Nat.lt_of_lt_of_le (i.tree.act x hx) c1.next) (fun _ => hkid) i1
        have w2 := (startRun_ok st.next st.act a).2.2.1 w1
        generalize startRun st.next st.act a = a2 at i2 c2 hs2 w2 he ⊢
        obtain ⟨i3, h3⟩ := ih (g.prog t 0) a2 w2 ⟨i2, _, _, hs2⟩ he
        have c3 := (h3 _ _ hs2).1.drop (fun q hq => Nat.ne_of_lt (hfr st i.tree q (by rw [← c1.fresh, ← c2.fresh]; exact hq)))
        have c := (c1.trans c2).trans c3
        obtain ⟨s', k1, k2, _⟩ := (c2.trans c3).ki _ s s1
        obtain ⟨i4, c4, _⟩ := attach_inv (T := Non) (E' := Non) (par := par) i3 k1 (fun h => absurd (k2.trans hroot) h) (fun p h => Nat.lt_of_lt_of_le (hp p h) c.next)
          (fun q hq => Nat.ne_of_lt (hfr st i.tree q (by rw [← c.fresh]; exact hq))) (fun _ h => .inr h)
        exact ⟨i4, c.trans c4⟩
    · -- the other kinds
      rename_i hk1 hk2
      have hcrw := (create_ok g par t w).2.2.1
      split at hx
      · rename_i he
        exfalso
        have gd : ∀ a : TS V X R, WF a → a.exc = true → (go g n (.destroyE st.next) a).exc = true := fun a w h => (go_good g n (.destroyE st.next) a w trivial).exc h
        have w0 := (startRun_ok st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh }).2.2.1 (wf_q hcrw rfl rfl rfl)
        have := gd _ (wf_q (go_good g n (.exec (g.prog t 0)) _ w0 trivial).wf rfl rfl rfl : WF { go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh }) with fresh := st.fresh }) he
        rw [show _ = false from hx] at this; cases this
      · rename_i he
        have he : (go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh })).exc = false := by simpa using he
        · rw [ite_eq_right (by rw [he]; simp)]
          obtain ⟨i1, c1, ⟨s, s1, s2, s3, s4, s5⟩, hn, hkid⟩ := create_inv (T := Non) (t := t) hp hr0 i
          have hnk : ∀ p s, (create g par t st).shp p = some s → st.next ∉ s.kids := by
            intro p s' h1 h2
            unfold TS.shp create at h1; simp only [oset] at h1
            split at h1
            · cases h1; cases h2
            · obtain ⟨s2, m1, _⟩ := i.tree.kid (p := p) (q := s') h1 h2
              exact Nat.lt_irrefl _ ((i.tree.lt _).mp ⟨s2, m1⟩)
          obtain ⟨r, r1, r2, r3⟩ : ∃ r, (create g par t st).effs st.next = some r ∧ r.shp = s ∧ r.deps = [] := by
            obtain ⟨r, r1, r2⟩ := shp_inv s1
            refine ⟨r, r1, r2, ?_⟩
            unfold create at r1; simp only [oset, ↓reduceIte] at r1; cases r1; rfl
          have hun : ¬ InU (create g par t st) st.next := by
            rintro ⟨s', h⟩
            obtain ⟨_, s2, h2, _⟩ := i.bat.u7 _ _ h
            exact Nat.lt_irrefl _ ((i.tree.lt _).mp ⟨s2, h2⟩)
          have hcn : (create g par t st).nfl = st.nfl ∧ (create g par t st).fresh = st.fresh := ⟨rfl, rfl⟩
          generalize create g par t st = a at i1 c1 s1 hn hkid hnk r1 hun hcn hcrw he ⊢
          have hroot : s.k ≠ .root := by rw [s2]; exact hk2
          have i1 := fresh_inv s1 hroot (by rw [s2]; exact hk1) hnk i1
          have hA : Ctx Non st { a with fresh := st.fresh } := by rw [← hcn.2]; exact c1
          generalize hA2 : ({ a with fresh := (st.next, st.nfl) :: st.fresh } : TS V X R) = a1 at he ⊢
          have i1 : Inv g.x Non Non (· = st.next) a1 := by
            have e : (st.next, st.nfl) :: st.fresh = (st.next, a.nfl) :: a.fresh := by rw [hcn.1, hcn.2]
            rw [← hA2, e]; exact i1
          have hsh : a1.shp = a.shp := by rw [← hA2]; rfl
          have hfr1 : a1.fresh = (st.next, st.nfl) :: st.fresh := by rw [← hA2]
          have w1 : WF a1 := by rw [← hA2]; exact wf_q hcrw rfl rfl rfl
          have hn1 : a1.next = a.next := by rw [← hA2]
          have r1' : a1.effs st.next = some r := by rw [← hA2]; exact r1
          obtain ⟨i2, c2, hs2⟩ := startRun_inv (T := Non) (H := Non) (a0 := st.act) r1' (fun x hx => by rw [hn1]; exact Nat.lt_of_lt_of_le (i.tree.act x hx) c1.next) (fun _ => by rw [hsh]; exact hkid)
            (i1.weak (H' := fun x => Non x ∨ x = st.next) (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ => .inr))
          have hFq : Fq (startRun st.next st.act a1) st.next := by
            unfold startRun; rw [r1']; dsimp only
            intro q hq hbr
            simp only [oset, ↓reduceIte] at hq; cases hq
            exact ⟨by simp [Ef.status], r3, by rw [← hA2]; exact hun⟩
          have w2 := (startRun_ok st.next st.act a1).2.2.1 w1
          generalize startRun st.next st.act a1 = a2 at i2 c2 hs2 w2 he hFq ⊢
          obtain ⟨i3, h3⟩ := ih (g.prog t 0) a2 w2 ⟨i2, _, _, hs2⟩ he
          obtain ⟨c3, hq3⟩ := h3 _ _ hs2
          have hq3 := hq3 ⟨(st.next, st.nfl), by rw [c2.fresh, hfr1]; simp, rfl⟩ hFq
          generalize go g n (.exec (g.prog t 0)) a2 = b at i3 c3 hq3 ⊢
          have c := (c2.weak (T' := (· = st.next)) (fun _ h => h.elim)).trans c3
          obtain ⟨s', k1, k2, k3⟩ := c.ki _ s (by rw [hsh]; exact s1)
          obtain ⟨s'', k4, k5, _⟩ := c2.ki _ s (by rw [hsh]; exact s1)
          have hfre : ∀ q ∈ st.fresh, q.1 ≠ st.next := fun q hq => Nat.ne_of_lt (hfr st i.tree q hq)
          obtain ⟨i4, c4⟩ := attachS_inv (T := Non) (par := par) i3 (c.fresh.trans hfr1) k1 (by rw [k2]; exact hroot) ((k3 hroot).trans s3) hfre (fun hb => hq3 (fun ⟨z, z1, z2⟩ => hb ⟨s', k1, by
            rw [k4] at z1; cases z1; rw [k2, ← k5]; exact z2⟩))
          refine ⟨i4, ?_⟩
          have c5 : Ctx (· = st.next) st { b with fresh := st.fresh } := by
            have := (hA.weak (T' := (· = st.next)) (fun _ h => h.elim))
            have c' : Ctx (· = st.next) { a with fresh := st.fresh } { b with fresh := st.fresh } := by
              rw [← hA2] at c
              exact ⟨c.fx, c.coll, rfl, c.nfl, c.next, c.ki, fun x hx ⟨q, h1, h2⟩ hq => c.fq x hx ⟨q, List.mem_cons_of_mem _ h1, h2⟩ hq⟩
            exact this.trans c'
          exact (c5.drop hfre).trans c4

/-- RunEffect (sec-runeffect), if its function keeps the invariant. -/
theorem runE_inv {n : Nat} (ih : ∀ (p : P V X) (st : TS V X R), WF st → PreI g (.exec p) st → (go g n (.exec p) st).exc = false → PostI g (.exec p) st (go g n (.exec p) st))
    (e : Nat) (st : TS V X R) (w : WF st) (i : Inv g.x Non Non (· = e) st) (hf : ∀ q ∈ st.fresh, q.1 ≠ e) (hb : ∀ r, st.effs e = some r → r.k.br = false)
    (hx : (go g (n + 1) (.runE e) st).exc = false) :
    Inv g.x Non Non Non (go g (n + 1) (.runE e) st) ∧ Ctx Non st (go g (n + 1) (.runE e) st) := by
  have dead : ∀ a : TS V X R, a.live e = false → Inv g.x Non Non (· = e) a → Inv g.x Non Non Non a := fun a hl i =>
    i.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun x o _ h => by
      have h : x = e := h
      subst h
      obtain ⟨s, m1, m2⟩ := o.live
      obtain ⟨r, m3, rfl⟩ := shp_inv m1
      rw [liveB_iff.mpr ⟨r, m3, m2⟩] at hl; cases hl)
  unfold go at hx ⊢
  split at hx
  · rename_i hr
    exact ⟨dead st (by unfold TS.live; rw [hr]; rfl) i, .refl _ _⟩
  · rename_i r hr
    split at hx
    · rename_i hd
      rw [ite_eq_left hd]
      exact ⟨dead st (by unfold TS.live; rw [hr]; simp [hd]) i, .refl _ _⟩
    · rename_i hd
      rw [ite_eq_right hd]
      dsimp only at hx ⊢
      generalize (if r.k = .block then _ else _ : List Nat) = ks at hx ⊢
      have i1 := cut_inv (e := e) ks (fun l => l.filter (fun c => !ks.contains c)) (fun _ _ h => (List.mem_filter.mp h).1) (fun q hq x hx hn => by
        refine Classical.byContradiction (fun h => hn (List.mem_filter.mpr ⟨hx, ?_⟩)); simpa using h) i
      have sp := (upE_kids_sp e (fun l => l.filter (fun c => !ks.contains c)) st).ctx (T := Non)
      have w1 := (upE_step' e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st (fun r => .refl r) (fun _ => rfl)).wf w
      have hro : ∀ x, (∃ s, (upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st).shp x = some s ∧ s.k ≠ .root) ↔ (∃ s, st.shp x = some s ∧ s.k ≠ .root) := by
        intro x; rw [upE_shp']; split
        · rename_i h; subst h; rw [hr, shp_some hr]; simp [Ef.shp]
        · rfl
      generalize upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st = a1 at i1 sp w1 hro hx ⊢
      have i1 : Inv g.x (fun x => Non x ∨ (x ∈ ks ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) (fun x => Non x ∨ (x ∈ ks ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) (· = e) a1 := by
        simp only [hro]; exact i1
      obtain ⟨i2, c2⟩ := act_inv (o := some e) (fun a h => by cases h; exact Nat.lt_of_lt_of_le (i.vl.lt e r hr) sp.next) i1
      have w2 : WF { a1 with act := some e } := wf_q w1 rfl rfl rfl
      have c2 := sp.trans c2
      have hsh2 : ({ a1 with act := some e } : TS V X R).shp = a1.shp := rfl
      rw [← hsh2] at i2
      generalize ({ a1 with act := some e } : TS V X R) = a2 at i2 c2 w2 hx ⊢
      have g3 := go_good g n (.kill ks) a2 w2 trivial
      have hx3 : (go g n (.kill ks) a2).exc = false ∧ ((tear g e (go g n (.kill ks) a2)).exc = false) := by
        have hex : (tear g e (go g n (.kill ks) a2)).exc = false := by
          cases h : (tear g e (go g n (.kill ks) a2)).exc with
          | false => rfl
          | true => rw [h] at hx; simp at hx
        exact ⟨live_of ((tear_ok g e _).1 (e + 1) (by omega)).exc hex, hex⟩
      obtain ⟨i3, c3⟩ := (kill_inv g n).2 ks a2 Non Non (· = e) Non w2 i2 (.inl hx3.1)
      generalize go g n (.kill ks) a2 = a3 at i3 c3 g3 hx hx3 ⊢
      obtain ⟨u4, _⟩ := tear_up (T := Non) g e i3.vl
      have i4 := u4.inv i3
      have w4 := (tear_ok g e a3).2.2.1 g3.wf
      have c4 := (c2.trans c3).trans u4.up.ctx
      generalize tear g e a3 = a4 at i4 w4 c4 hx hx3 ⊢
      have hact : ∀ a, st.act = some a → a < a4.next := fun a h => Nat.lt_of_lt_of_le (i.tree.act a h) c4.next
      split
      · rename_i hc
        have hl : a4.live e = false := by rw [hx3.2] at hc; simpa using hc
        obtain ⟨i5, c5⟩ := act_inv hact (dead a4 hl i4)
        exact ⟨i5, c4.trans c5⟩
      · rename_i hc
        rw [ite_eq_right hc] at hx
        have hl : a4.live e = true := by rw [hx3.2] at hc; simpa using hc
        obtain ⟨q, hq, _⟩ := liveB_iff.mp hl
        have hbq : q.k.br = false := by
          obtain ⟨s', k1, k2, _⟩ := c4.ki e _ (shp_some hr)
          rw [shp_some hq] at k1; cases k1
          rw [show q.k = r.k from k2]; exact hb r hr
        obtain ⟨i5, c5, hs5⟩ := startRun_inv (T := Non) (H := Non) hq hact (fun h => by rw [hbq] at h; cases h) (i4.weak (H' := fun x => Non x ∨ x = e) (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ => .inr))
        have w5 := (startRun_ok e st.act a4).2.2.1 w4
        generalize startRun e st.act a4 = a5 at i5 c5 hs5 w5 hx ⊢
        obtain ⟨i6, h6⟩ := ih _ a5 w5 ⟨i5, _, _, hs5⟩ hx
        have c := c4.trans c5
        exact ⟨i6, c.trans ((h6 _ _ hs5).1.drop (by rw [c.fresh]; exact hf))⟩

end

end SvelteReactivity.Pkg07Reactivity13
