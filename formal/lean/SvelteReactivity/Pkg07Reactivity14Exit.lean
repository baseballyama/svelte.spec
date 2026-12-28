/-
  Annex D.1, package 07-reactivity-14: what holds in the state in which an exception leaves a task of the machine: the effect
  tree is well formed, no effect was destroyed or paused without a reason (`Lf`), and the first runs in progress are those of
  the start. Nothing is said about the marks: step 3.b of sec-flushbatch drops them.

  Clause references: sec-createeffect, sec-runeffect, sec-updatereaction, sec-flush, sec-flushbatch, sec-processbatch.
-/
import SvelteReactivity.Pkg07Reactivity14Exc

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity14

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)
open SvelteReactivity.Pkg07Reactivity13

variable {V X R : Type}

/-- Every effect: as an assumption of the coverage it says nothing. -/
def All : Nat → Prop := fun _ => True

section
variable [Inhabited V] [DecidableEq V] [Keep V X] {g : G V X R}

theorem cov_all (H : Nat → Prop) (st : TS V X R) : Cov All H st := fun _ _ _ _ => .inl (.base (.inl trivial))

/-- The invariant without the coverage. -/
theorem all_inv {E A H : Nat → Prop} {st : TS V X R} (i : Inv g.x E A H st) : Inv g.x E All Non st :=
  ⟨i.tree, i.bat, i.vl, cov_all _ _⟩

/-- What holds when an exception leaves a task that started in `a`. -/
structure Xp (g : G V X R) (a b : TS V X R) : Prop where
  inv : Inv g.x Non All Non b
  fresh : b.fresh = a.fresh
  lf : Lf Non a b

theorem Xp.after {a b c : TS V X R} (hc : Cl a) (hf : b.fresh = a.fresh) (l : Lf Non a b) (x : Xp g b c) : Xp g a c :=
  ⟨x.inv, x.fresh.trans hf, l.trans hc x.lf (fun _ => id) (fun _ => id)⟩

theorem raise_inv {E A H : Nat → Prop} {st : TS V X R} (i : Inv g.x E A H st) : Inv g.x E A H (raise st) := by
  have u : UpV g.x Non st (raise st) := .of' i.vl (by apply up_q <;> rfl) rfl ⟨rfl, rfl⟩
  exact u.inv i

theorem raise_xp {E A H : Nat → Prop} {a b : TS V X R} (i : Inv g.x E A H b) (hE : ∀ x, ¬ E x) (hf : b.fresh = a.fresh) (l : Lf Non a b) (hc : Cl a) : Xp g a (raise b) :=
  ⟨raise_inv (all_inv (i.weak (E' := Non) (fun x _ _ _ _ h => (hE x h).elim) (fun _ _ => id) (fun _ _ _ => id))), hf,
    l.trans hc (Lf.shp (P := Non) (b := raise b) ⟨[], by simp [raise]⟩ rfl) (fun _ => id) (fun _ => id)⟩

theorem upE_congr {e : Nat} {F G : Ef V X → Ef V X} {st : TS V X R} {r : Ef V X} (hr : st.effs e = some r) (h : F r = G r) : upE e F st = upE e G st := by
  unfold upE; rw [hr]; dsimp only; rw [h]

theorem abrupt_shp (st : TS V X R) : (abrupt st).shp = st.shp := by
  unfold abrupt; split
  · rfl
  · rename_i f fs _
    show (if st.live f.e then _ else st : TS V X R).shp = _
    split
    · exact (weaken_shp _ _).trans (upE_shp (e := f.e) (f := fun r => { r with deps := f.acc, ran := true }) (fun _ => rfl) st)
    · rfl

/-- The end of a run that throws (step 8 of sec-updatereaction). -/
theorem abrupt_xp (hoff : Keep.off V X) {a st : TS V X R} (x : Xp g a st) (hc : Cl a) : Xp g a (abrupt st) := by
  obtain ⟨i, hf, l⟩ := x
  have l' : Lf Non a (abrupt st) := l.trans hc (Lf.shp (P := Non) (abrupt_ends st).later.1 (abrupt_shp st)) (fun _ => id) (fun _ => id)
  suffices h : Inv g.x Non All Non (abrupt st) ∧ (abrupt st).fresh = st.fresh from ⟨h.1, h.2.trans hf, l'⟩
  clear l'
  unfold abrupt; split
  · exact ⟨raise_inv i, rfl⟩
  · rename_i f fs hs
    split
    · rename_i hl
      obtain ⟨r, hr, hd⟩ := liveB_iff.mp hl
      rw [upE_congr (G := fun q => { q with deps := f.acc, ran := true, td := r.td }) hr rfl]
      obtain ⟨i1, c1, s1, _, _, _, ⟨q, q1, _, q3, _⟩, _⟩ := commit_inv r.td hs hr hd i
      obtain ⟨i2, c2, _⟩ := pop_inv (T := Non) (p := false) (s1.trans hs) i1 (fun _ q' h1 _ _ => by
        rw [q1] at h1; cases h1; exact ⟨.inl q3, fun _ => .inr (.inr (.inr hoff))⟩)
      exact ⟨raise_inv i2, c2.fresh.trans c1.fresh⟩
    · rename_i hl
      obtain ⟨i2, c2, _⟩ := pop_inv (T := Non) (p := false) hs i (fun _ q' h1 h2 _ => absurd (liveB_iff.mpr ⟨q', h1, h2⟩) hl)
      exact ⟨raise_inv i2, c2.fresh⟩

theorem abrupt_dry (st : TS V X R) : (abrupt st).dry = st.dry := by
  unfold abrupt; split
  · rfl
  · rename_i f fs _
    show (if st.live f.e then _ else st : TS V X R).dry = _
    split
    · have h : ∀ b : TS V X R, (weaken f b).dry = b.dry := fun b => by
        unfold weaken; split
        · rfl
        · exact (upE_fields _ _ b).2.2.2.2.2.2.2.2
      exact (h _).trans (upE_fields _ _ st).2.2.2.2.2.2.2.2
    · rfl

/-- What user code destroys with a request (`unmount`, the function that `$effect.root` returned, the end of an outro). -/
theorem ask_lf (g : G V X R) {n e : Nat} {st : TS V X R} (i : Inv g.x Non Non Non st) (w : WF st) (h : Ok (go g n (.destroyE e) (emit (.ask e) st))) :
    Lf Non st (go g n (.destroyE e) (emit (.ask e) st)) := by
  have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
  have u : UpV g.x Non st (emit (.ask e) st) := .of' i.vl (emit_up (.ask e) st Non) rfl ⟨rfl, rfl⟩
  have l0 := (kill_lf g n).1 e _ Non Non Non (s.wf w) (u.inv i) h
  have l1 := (Lf.shp (P := Non) (b := emit (.ask e) st) ⟨[.ask e], rfl⟩ rfl).trans i.tree.cl l0 (W := (· = e)) (fun _ h => h.elim) (fun _ => id)
  refine l1.absorb (fun x _ l _ _ he hx => .inl ?_)
  obtain ⟨m, hm⟩ := l0.ev
  have : l = .ask e :: m := List.append_cancel_left (he.symm.trans (by rw [hm]; simp [emit]))
  rw [this, show x = e from hx]; simp

/-- The first run of `c` failed: `c` is taken off the first runs in progress. It has no place in the tree. -/
theorem unfresh_inv {c n0 : Nat} {l : List (Nat × Nat)} {st : TS V X R} (hf : st.fresh = (c, n0) :: l) (i : Inv g.x Non All Non st) :
    Inv g.x (· = c) All Non { st with fresh := l } := by
  refine ⟨⟨i.tree.1, i.tree.2, i.tree.3, i.tree.4, fun k1 k2 k3 k4 => ?_, i.tree.6, fun q hq => i.tree.7 q (by rw [hf]; exact List.mem_cons_of_mem _ hq), i.tree.8, i.tree.9⟩,
    ⟨i.bat.1, i.bat.2, i.bat.3, i.bat.4, i.bat.5, i.bat.6, i.bat.7⟩, ⟨i.vl.1, i.vl.2, ⟨i.vl.3.1, i.vl.3.2⟩, i.vl.4⟩, cov_all _ _⟩
  rcases i.tree.5 k1 k2 k3 k4 with k | ⟨q, k, k'⟩ | k
  · exact .inl k
  · rw [hf] at k
    rcases List.mem_cons.mp k with k | k
    · subst k; exact .inr (.inr k'.symm)
    · exact .inr (.inl ⟨q, k, k'⟩)
  · exact k.elim

/-- The failed creation of `c` destroys it (step 5 of sec-createeffect). -/
theorem undo_xp {n c : Nat} {a b : TS V X R} (wb : WF b) (i : Inv g.x (· = c) All Non b) (hf : b.fresh = a.fresh) (l : Lf Non a b) (hc : Cl a)
    (hn : a.shp c = none) (hd : (go g n (.destroyE c) b).dry = false) : Xp g a (go g n (.destroyE c) b) := by
  obtain ⟨i2, c2, d2⟩ := (kill_inv g n).1 c b _ _ Non Non wb i (.inr hd)
  have l2 := (kill_lf g n).1 c b _ _ Non wb i (.inr hd)
  refine ⟨i2.weak (fun x s h1 h2 _ h => ?_) (fun _ _ => id) (fun _ _ _ => id), c2.fresh.trans hf, ?_⟩
  · have h : x = c := h
    subst h; obtain ⟨r, k1, rfl⟩ := shp_inv h1
    have h2 : r.dead = false := h2
    rw [d2 r k1] at h2; cases h2
  · refine (l.trans hc l2 (W := (· = c)) (fun _ h => h.elim) (fun _ => id)).absorb (fun x s _ hs _ _ hx => ?_)
    have hx : x = c := hx
    subst hx; rw [hn] at hs; cases hs

end

section
variable [Inhabited V] [DecidableEq V] [Keep V X] (g : G V X R) (hg : g.x.Acyclic) (hoff : Keep.off V X)
include hg hoff

/-- **Every task that an exception leaves**, with fuel left. -/
theorem go_xp : ∀ (n : Nat) (t : T V X) (st : TS V X R), WF st → Pre t st → PreI g t st → st.exc = false → (go g n t st).exc = true → (go g n t st).dry = false →
    Xp g st (go g n t st) := by
  intro n
  induction n with
  | zero => intro t st _ _ _ _ _ h; unfold go at h; cases h
  | succ n ih =>
    intro t st w hp hi h0 hx hd
    have wfgo : ∀ (t : T V X) (a : TS V X R), WF a → Pre t a → WF (go g n t a) := fun t a w hp => (go_good g n t a w hp).wf
    have no : ∀ {b : Bool}, b = st.exc → b = true → False := fun h1 h2 => by rw [h1, h0] at h2; cases h2
    have sh : ∀ {a b : TS V X R}, Step a b → b.shp = a.shp → Lf Non a b := fun h k => .shp h.later.1 k
    have q : ∀ {a b : TS V X R}, b.ev = a.ev → b.shp = a.shp → Lf Non a b := fun h k => .shp ⟨[], by rw [h]; simp⟩ k
    have tr : ∀ {a b c : TS V X R}, Cl a → Lf Non a b → Lf Non b c → Lf Non a c := fun hc h k => h.trans hc k (fun _ => id) (fun _ => id)
    -- the first of two tasks, if it ends normally
    have fst : ∀ (t : T V X) (a : TS V X R), WF a → Pre t a → PreI g t a → (go g n t a).exc = false → PostI g t a (go g n t a) ∧ Lf Non a (go g n t a) :=
      fun t a w hp hi h => ⟨go_inv g hg n t a w hp hi h, go_lf g hg n t a w hp hi h⟩
    cases t with
    | destroyE e => exact hi.elim
    | kill cs => exact hi.elim
    | runE e =>
      obtain ⟨i, hf⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx hd ⊢
      split at hx
      · exact (no rfl hx).elim
      · rename_i r hr
        rw [hr] at hd; dsimp only at hd
        split at hx
        · exact (no rfl hx).elim
        · rename_i hdd
          rw [ite_eq_right hdd] at hd ⊢
          dsimp only at hx hd ⊢
          have hks : ∀ x, x ∈ (if r.k = .block then r.kids.filter (fun c => !(st.effs c).any (·.k = .branch)) else r.kids) → x ∈ r.kids := by
            intro x h; split at h
            · exact (List.mem_filter.mp h).1
            · exact h
          generalize (if r.k = .block then _ else _ : List Nat) = ks at hx hks hd ⊢
          have i1 := cut_inv (e := e) ks (fun l => l.filter (fun c => !ks.contains c)) (fun _ _ h => (List.mem_filter.mp h).1) (fun q hq x hx hn => by
            refine Classical.byContradiction (fun h => hn (List.mem_filter.mpr ⟨hx, ?_⟩)); simpa using h) i
          have l1 : Lf Non st { upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st with act := some e } := by
            have := Lf.upE (P := Non) e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st (fun _ _ => ⟨rfl, fun _ => rfl, rfl, rfl⟩)
            exact ⟨this.ev, this.ki, this.de, this.dd, this.pa, this.ih⟩
          have w1 := (upE_step' e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st (fun r => .refl r) (fun _ => rfl)).wf w
          have sp := (upE_kids_sp e (fun l => l.filter (fun c => !ks.contains c)) st).ctx (T := Non)
          have x1 : (upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st).exc = false := (upE_exc ..).trans h0
          have hro : ∀ x, (∃ s, (upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st).shp x = some s ∧ s.k ≠ .root) ↔ (∃ s, st.shp x = some s ∧ s.k ≠ .root) := by
            intro x; rw [upE_shp']; split
            · rename_i h; subst h; rw [hr, shp_some hr]; simp [Ef.shp]
            · rfl
          generalize upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st = a1 at i1 l1 sp w1 x1 hro hx hd ⊢
          have i1 : Inv g.x (fun x => Non x ∨ (x ∈ ks ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) (fun x => Non x ∨ (x ∈ ks ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) (· = e) a1 := by
            simp only [hro]; exact i1
          obtain ⟨i2, c2⟩ := act_inv (o := some e) (fun a h => by cases h; exact Nat.lt_of_lt_of_le (i.vl.lt e r hr) sp.next) i1
          have c2 := sp.trans c2
          have w2 : WF { a1 with act := some e } := wf_q w1 rfl rfl rfl
          have hsh2 : ({ a1 with act := some e } : TS V X R).shp = a1.shp := rfl
          have x2 : ({ a1 with act := some e } : TS V X R).exc = false := x1
          rw [← hsh2] at i2
          generalize ({ a1 with act := some e } : TS V X R) = a2 at i2 c2 l1 w2 x2 hx hd ⊢
          have g3 := go_good g n (.kill ks) a2 w2 trivial
          have w4 := (tear_ok g e (go g n (.kill ks) a2)).2.2.1 g3.wf
          -- nothing fails before the function starts
          have hd4 : (tear g e (go g n (.kill ks) a2)).dry = false := by
            split at hd
            · exact hd
            · exact live_of ((startRun_ok e st.act _).1 (e + 1) (by omega)).dry.trans (live_of (go_good g n (.exec (g.prog r.t r.runs)) _ ((startRun_ok e st.act _).2.2.1 w4) trivial).dry hd)
          have hd3 : (go g n (.kill ks) a2).dry = false := ((tear_ok g e _).1 (e + 1) (by omega)).dry.symm.trans hd4
          have x3 : (go g n (.kill ks) a2).exc = false := ((kill_exc g n).2 ks a2 w2 hd3).trans x2
          have x4 : (tear g e (go g n (.kill ks) a2)).exc = false := (tear_exc g e _).trans x3
          have l3 := (kill_lf g n).2 ks a2 Non Non (· = e) w2 i2 (.inl x3)
          obtain ⟨i3, c3⟩ := (kill_inv g n).2 ks a2 Non Non (· = e) Non w2 i2 (.inl x3)
          generalize go g n (.kill ks) a2 = a3 at i3 c3 l3 g3 w4 x4 hx hd ⊢
          have l4 : Lf Non a3 (tear g e a3) := .shp (tear_later g e a3).1 (tear_shp e a3)
          obtain ⟨u4, _⟩ := tear_up (T := Non) g e i3.vl
          have i4 := u4.inv i3
          have c4 := (c2.trans c3).trans u4.up.ctx
          generalize tear g e a3 = a4 at i4 c4 w4 l4 x4 hx hd ⊢
          have l14 := (l1.trans hcl l3 (W := (· ∈ ks)) (fun _ h => h.elim) (fun _ => id)).trans hcl l4 (W := (· ∈ ks)) (fun _ => id) (fun _ h => h.elim)
          split at hx
          · have hx : a4.exc = true := hx
            rw [x4] at hx; cases hx
          · rename_i hc
            rw [ite_eq_right hc] at hd ⊢
            have hl : a4.live e = true := by rw [x4] at hc; simpa using hc
            obtain ⟨r4, hr4, _⟩ := liveB_iff.mp hl
            have hbq : r4.k.br = false := by
              obtain ⟨s', k1, k2, _⟩ := l14.ki e _ (shp_some hr)
              rw [shp_some hr4] at k1; cases k1
              rw [show r4.k = r.k from k2]; exact (hp r hr).2
            obtain ⟨i5, c5, hs5⟩ := startRun_inv (T := Non) (H := Non) (a0 := st.act) hr4 (fun a h => Nat.lt_of_lt_of_le (i.tree.act a h) c4.next)
              (fun h => by rw [hbq] at h; cases h) (i4.weak (H' := fun x => Non x ∨ x = e) (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ => .inr))
            obtain ⟨_, u2, u3, _, u5⟩ := startRun_ok e st.act a4
            have hev5 := (u5 r4 hr4).2
            have l5 : Lf Non a4 (startRun e st.act a4) := .shp u2.1 (startRun_shp e st.act a4)
            have w5 := u3 w4
            have x5 := (startRun_exc e st.act a4).trans x4
            generalize startRun e st.act a4 = a5 at i5 c5 hs5 w5 l5 hev5 x5 hx hd ⊢
            obtain ⟨i6, f6, l6⟩ := ih (.exec _) a5 w5 trivial ⟨i5, _, _, hs5⟩ x5 hx hd
            refine ⟨i6, f6.trans (c5.fresh.trans c4.fresh), ?_⟩
            refine ((l14.trans hcl l5 (W := (· ∈ ks)) (fun _ => id) (fun _ h => h.elim)).trans hcl l6 (W := (· ∈ ks)) (fun _ => id) (fun _ h => h.elim)).absorb (fun x s m hs hnr he hx => ?_)
            -- the destroyed children have the parent `e`, which started a run
            obtain ⟨s', m1, m2⟩ := i.tree.kid (shp_some hr) (hks x hx)
            rw [hs] at m1; cases m1
            refine .inr (.inl ⟨e, m2 hnr, .inl ?_⟩)
            obtain ⟨l0, h0⟩ := l14.ev
            obtain ⟨m', hm⟩ := l6.ev
            have : m = (l0 ++ [.start e]) ++ m' := List.append_cancel_left (he.symm.trans (by rw [hm, hev5, h0]; simp))
            rw [this]; simp
    | exec p =>
      obtain ⟨i, e0, l0, hs⟩ := hi
      have hcl := i.tree.cl
      have next : ∀ (p' : P V X) (a' : TS V X R), WF a' → Inv g.x Non Non Non a' → a'.fresh = st.fresh → stkE a' = stkE st → Lf Non st a' → a'.exc = false →
          (go g n (.exec p') a').exc = true → (go g n (.exec p') a').dry = false → Xp g st (go g n (.exec p') a') := fun p' a' w' i' hf' hs' l h1 h2 h3 =>
        (ih (.exec p') a' w' trivial ⟨i', e0, l0, hs'.trans hs⟩ h1 h2 h3).after hcl hf' l
      have up : ∀ a' : TS V X R, Step st a' → UpV g.x Non st a' → a'.exc = st.exc → ∀ p', (go g n (.exec p') a').exc = true → (go g n (.exec p') a').dry = false → Xp g st (go g n (.exec p') a') :=
        fun a' s u h1 p' h2 h3 => next p' a' (s.wf w) (u.inv i) u.up.sh.fresh s.stk (sh s u.up.sh.shp) (h1.trans h0) h2 h3
      have sub : ∀ (b : TS V X R) (q : P V X), WF b → (b.exc = false → (Inv g.x Non Non Non b ∧ b.fresh = st.fresh) ∧ stkE b = stkE st ∧ Lf Non st b) → (b.exc = true → b.dry = false → Xp g st b) →
          (if b.exc = true then abrupt b else go g n (.exec q) b).exc = true → (if b.exc = true then abrupt b else go g n (.exec q) b).dry = false → Xp g st (if b.exc = true then abrupt b else go g n (.exec q) b) := by
        intro b q wb hb hb2 h h'
        by_cases he : b.exc = true
        · rw [ite_eq_left he] at h' ⊢
          have hdb : b.dry = false := by
            cases h1 : b.dry with
            | false => rfl
            | true => rw [abrupt_dry, h1] at h'; cases h'
          exact abrupt_xp hoff (hb2 he hdb) hcl
        · rw [ite_eq_right he] at h h' ⊢
          have he : b.exc = false := by simpa using he
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb he
          exact next q b wb h1 h2 h3 h4 he h h'
      unfold go at hx hd ⊢
      cases p with
      | ret td => exact (no (commit_exc g td st) hx).elim
      | throw => exact abrupt_xp hoff ⟨all_inv i, rfl, .refl st⟩ hcl
      | read s k => exact up _ (rd_step g _ s st) (rd_up g hg _ s i.vl id) (rd_exc g _ s st) _ hx hd
      | readU s k => exact up _ (rd_step g _ s st) (rd_up g hg _ s i.vl (fun h => by cases h)) (rd_exc g _ s st) _ hx hd
      | write i' v nx => exact up _ (wr_step g i' v st) (wr_up g i' v i.vl).1 (wr_exc g i' v st) _ hx hd
      | assign j v nx => exact up _ (asg_step g j v st) (asg_up g hg j v i.vl).1 (asg_exc g j v st) _ hx hd
      | spawn t k =>
        have gg := go_good g n (.spawn st.act t) st w trivial
        have hpre : PreI g (.spawn st.act t) st := ⟨i, i.tree.act⟩
        exact sub _ _ gg.wf (fun h => let ⟨⟨k1, k2⟩, k3⟩ := fst (.spawn st.act t) st w trivial hpre h; ⟨⟨k1, k2.fresh⟩, gg.stk (.inl h), k3⟩) (ih _ st w trivial hpre h0) hx hd
      | spawnAt p t k =>
        dsimp only at hx hd ⊢
        split at hx
        · rename_i hl
          rw [ite_eq_left hl] at hd ⊢
          have gg := go_good g n (.spawn (some p) t) st w trivial
          have hpre : PreI g (.spawn (some p) t) st := ⟨i, fun q hq => by cases hq; obtain ⟨r, hr, _⟩ := liveB_iff.mp hl; exact i.vl.lt _ r hr⟩
          exact sub _ _ gg.wf (fun h => let ⟨⟨k1, k2⟩, k3⟩ := fst (.spawn (some p) t) st w trivial hpre h; ⟨⟨k1, k2.fresh⟩, gg.stk (.inl h), k3⟩) (ih _ st w trivial hpre h0) hx hd
        · rename_i hl
          rw [ite_eq_right hl]
          exact abrupt_xp hoff ⟨all_inv i, rfl, .refl st⟩ hcl
      | flush nx =>
        have gg := go_good g n .fsync st w trivial
        exact sub _ _ gg.wf (fun h => let ⟨⟨k1, k2, _⟩, k3⟩ := fst .fsync st w trivial i h; ⟨⟨k1, k2.fresh⟩, gg.stk (.inl h), k3⟩) (ih .fsync st w trivial i h0) hx hd
      | destroy e nx =>
        have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
        have gg := go_good g n (.destroyE e) (emit (.ask e) st) (s.wf w) trivial
        have u : UpV g.x Non st (emit (.ask e) st) := .of' i.vl (emit_up (.ask e) st Non) rfl ⟨rfl, rfl⟩
        refine sub _ _ gg.wf (fun h => ?_) (fun h h' => ?_) hx hd
        · obtain ⟨k1, k2, _⟩ := (kill_inv g n).1 e _ Non Non Non Non (s.wf w) (u.inv i) (.inl h)
          exact ⟨⟨k1, k2.fresh⟩, (gg.stk (.inl h)).trans s.stk, ask_lf g i w (.inl h)⟩
        · have := (kill_exc g n).1 e _ (s.wf w) h'
          rw [h] at this
          have this : true = st.exc := this
          exact (no this rfl).elim
      | pause e nx => exact next _ _ ((pauseE_step e st).wf w) (pause_inv (T := Non) e i).1 (pause_inv (T := Non) e i).2.fresh (pauseE_step e st).stk (pause_lf e st) ((pauseE_exc e st).trans h0) hx hd
      | resume e nx => exact next _ _ ((resumeE_step e st).wf w) (resume_inv (T := Non) e i).1 (resume_inv (T := Non) e i).2.fresh (resumeE_step e st).stk (resume_lf e st) ((resumeE_exc e st).trans h0) hx hd
      | kids k => exact next _ _ w i rfl rfl (.refl st) h0 hx hd
      | out v nx => exact up _ (emit_step (.log v) (fun _ => rfl) st) (.of' i.vl (emit_up (.log v) st Non) rfl ⟨rfl, rfl⟩) rfl _ hx hd
    | spawn par t =>
      obtain ⟨i, hpar⟩ := hi
      have hcl := i.tree.cl
      have hnew : st.shp st.next = none := by
        cases h : st.shp st.next with
        | none => rfl
        | some s => exact absurd ((i.tree.lt _).mp ⟨s, h⟩) (Nat.lt_irrefl _)
      -- a new effect that runs now
      have run : ∀ a s : TS V X R, WF a → Lf Non st a → a.next = st.next → s.shp = (create g par t a).shp → s.ev = (create g par t a).ev → WF s → s.exc = false →
          Inv g.x Non Non (· = st.next) s → (∀ a, st.act = some a → a < s.next) → (∀ y, ¬ Kid s.shp st.next y) →
          (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)).exc = true → (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)).dry = false →
          Inv g.x Non All Non (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)) ∧ (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)).fresh = s.fresh ∧
            Lf Non st (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)) := by
        intro a s wa la hn h1 h2 ws xs is hact hkid h h'
        have l1 : Lf Non st s := by
          have := tr hcl la (create_lf (g := g) par t wa)
          exact ⟨by rw [h2]; exact this.ev, by rw [h1]; exact this.ki, by rw [h1, h2]; exact this.de, by rw [h1, h2]; exact this.dd, by rw [h1, h2]; exact this.pa, fun j => by have := this.ih j; unfold Ih at this ⊢; rw [h1, h2]; exact this⟩
        obtain ⟨r, hr⟩ : ∃ r, s.effs st.next = some r := by
          obtain ⟨_, _, _, _, _, r, c6, _⟩ := create_ok g par t wa
          obtain ⟨r', h3, _⟩ := shp_inv (h1 ▸ shp_some c6)
          exact ⟨r', hn ▸ h3⟩
        obtain ⟨i2, c2, hs2⟩ := startRun_inv (T := Non) (H := Non) (a0 := st.act) hr hact (fun _ => hkid) (is.weak (H' := fun x => Non x ∨ x = st.next) (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ => .inr))
        obtain ⟨u1, u2, u3, _⟩ := startRun_ok st.next st.act s
        have l2 : Lf Non s (startRun st.next st.act s) := .shp u2.1 (startRun_shp st.next st.act s)
        obtain ⟨x1, x2, x3⟩ := ih (.exec (g.prog t 0)) _ (u3 ws) trivial ⟨i2, _, _, hs2⟩ ((startRun_exc ..).trans xs) h h'
        exact ⟨x1, x2.trans c2.fresh, tr hcl (tr hcl l1 l2) x3⟩
      unfold go at hx hd ⊢; dsimp only at hx hd ⊢
      split at hx
      · rename_i hg0
        rw [ite_eq_left hg0]
        exact raise_xp i (fun _ => id) rfl (.refl st) hcl
      · rename_i hg0
        rw [ite_eq_right hg0] at hd ⊢
        have hr0 : par = none → g.kind t = .root := by
          intro h; subst h; simpa using hg0
        split at hx
        · refine (no ?_ hx).elim
          refine (attach_exc ..).trans ?_
          split
          · rfl
          · exact scheduleE_exc ..
        · rename_i hk
          have w0 := (ensure_step st).wf w
          have w1 := (create_ok g par t w0).2.2.1
          by_cases he : (go g n (.exec (g.prog t 0)) (startRun st.next st.act (create g par t (ensure st)))).exc = true
          · rw [hk] at hd; dsimp only at hd
            rw [ite_eq_left he] at hd ⊢
            have u0 := ensure_up st Non
            have hen : (ensure st).next = st.next := u0.sh.next
            have i0 : Inv g.x Non Non Non (ensure st) := (UpV.of' i.vl u0 (d_eq st).1 (by unfold ensure; split <;> exact .refl _)).inv i
            obtain ⟨i1, c1, ⟨s, s1, s2, _⟩, _, hkid⟩ := create_inv (T := Non) (t := t) (par := par) (st := ensure st) (by rw [hen]; exact hpar) hr0 i0
            rw [hen] at i1 s1 hkid
            have i1 : Inv g.x Non Non (· = st.next) (create g par t (ensure st)) := i1.weak (fun x s' h1 _ h3 h4 => by
              have h4 : x = st.next := h4
              subst h4; rw [s1] at h1; cases h1; exact absurd (s2.trans hk) h3) (fun _ _ => id) (fun _ _ _ => id)
            have gb := go_good g n (.exec (g.prog t 0)) _ ((startRun_ok st.next st.act _).2.2.1 w1) trivial
            have hdb := live_of (go_good g n (.destroyE st.next) _ gb.wf trivial).dry hd
            obtain ⟨j1, j2, j3⟩ := run (ensure st) _ w0 (sh (ensure_step st) (ensure_shp st)) hen rfl rfl w1 ((ensure_exc st).trans h0) i1
              (fun x hx => Nat.lt_of_lt_of_le (i.tree.act x hx) (hen ▸ c1.next)) hkid he hdb
            exact undo_xp gb.wf (j1.weak (fun _ _ _ _ _ h => h.elim) (fun _ _ => id) (fun _ _ _ => id)) (j2.trans (u0.sh.fresh)) j3 hcl hnew hd
          · rw [ite_eq_right he] at hx
            rw [attach_exc] at hx; exact absurd hx he
        · rename_i hk1 hk2
          have w1 := (create_ok g par t w).2.2.1
          have w2 : WF { create g par t st with fresh := (st.next, st.nfl) :: st.fresh } := wf_q w1 rfl rfl rfl
          have hd : (if (go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh })).exc = true then
              go g n (.destroyE st.next) { go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh }) with fresh := st.fresh }
            else attachS par st.next st.nfl (go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh }))).dry = false := by
            revert hd; split
            · rename_i h; exact absurd h hk1
            · rename_i h; exact absurd h hk2
            · exact id
          by_cases he : (go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh })).exc = true
          · rw [ite_eq_left he] at hd ⊢
            obtain ⟨i1, c1, ⟨s, s1, s2, _⟩, _, hkid⟩ := create_inv (T := Non) (t := t) hpar hr0 i
            have hnk : ∀ p s, (create g par t st).shp p = some s → st.next ∉ s.kids := by
              intro p s' h1 h2
              unfold TS.shp create at h1; simp only [oset] at h1
              split at h1
              · cases h1; cases h2
              · obtain ⟨s2, m1, _⟩ := i.tree.kid (p := p) (q := s') h1 h2
                exact Nat.lt_irrefl _ ((i.tree.lt _).mp ⟨s2, m1⟩)
            have i2 := fresh_inv s1 (by rw [s2]; exact hk2) (by rw [s2]; exact hk1) hnk i1
            have gb := go_good g n (.exec (g.prog t 0)) _ ((startRun_ok st.next st.act _).2.2.1 w2) trivial
            have wb : WF { go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh }) with fresh := st.fresh } := wf_q gb.wf rfl rfl rfl
            have hdb : (go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh })).dry = false :=
              live_of (go_good g n (.destroyE st.next) _ wb trivial).dry hd
            obtain ⟨j1, j2, j3⟩ := run st { create g par t st with fresh := (st.next, st.nfl) :: st.fresh } w (.refl st) rfl rfl rfl w2 h0 i2
              (fun x hx => Nat.lt_of_lt_of_le (i.tree.act x hx) c1.next) hkid he hdb
            exact undo_xp wb (unfresh_inv j2 j1) rfl (tr hcl j3 (q rfl rfl)) hcl hnew hd
          · rw [ite_eq_right he] at hx
            rw [attachS_exc] at hx; exact absurd hx he
    | fsync =>
      have i : Inv g.x Non Non Non st := hi
      have hcl := i.tree.cl
      unfold go at hx hd ⊢
      split at hx
      · exact (no rfl hx).elim
      · rename_i hc; rw [ite_eq_right hc] at hd ⊢
        dsimp only at hx hd ⊢
        obtain ⟨i1, c1, h1⟩ := nfl_inv i
        by_cases he : (go g n .flush { st with nfl := st.nfl + 1 }).exc = true
        · rw [ite_eq_left he] at hd ⊢
          have x := ih .flush { st with nfl := st.nfl + 1 } (wf_q w rfl rfl rfl) trivial ⟨i1, h1⟩ h0 he hd
          exact Xp.after (b := { st with nfl := st.nfl + 1 }) hcl rfl (q rfl rfl) x
        · rw [ite_eq_right he] at hx; exact absurd hx he
    | flush =>
      obtain ⟨i, hF⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx hd ⊢
      split at hx
      · exact (no rfl hx).elim
      · rename_i b hc
        rw [hc] at hd; dsimp only at hx hd ⊢
        obtain ⟨i1, c1, f1, _⟩ := openB_inv (T := Non) hc i
        have w1 := (openB_step b st).wf w
        have l1 := sh (openB_step b st) (openB_shp b st)
        have x1 := (openB_exc b st).trans h0
        generalize openB b st = a1 at i1 c1 f1 w1 l1 x1 hx hd ⊢
        have w2 := wfgo .loop a1 w1 trivial
        have hpre : PreI g (.loop : T V X) a1 := ⟨i1, c1.hf hF, _, _, f1, rfl, rfl, rfl⟩
        by_cases he : (go g n .loop a1).exc = true
        · rw [ite_eq_left he] at hd ⊢
          exact (ih .loop a1 w1 trivial hpre x1 he hd).after hcl c1.fresh l1
        · rw [ite_eq_right he] at hx hd ⊢
          have he : (go g n .loop a1).exc = false := by simpa using he
          obtain ⟨⟨i2, c2, k2⟩, l2⟩ := fst .loop a1 w1 trivial hpre he
          obtain ⟨f2, k3, _, k4, k5⟩ := k2 _ _ f1
          generalize go g n .loop a1 = a2 at i2 c2 k3 k5 w2 l2 he hx hd ⊢
          obtain ⟨i3, c3, m1, f3, m2, m3, m4, m5, m6⟩ := commitB_inv (T := Non) k3 k5 i2
          have w3 := (commitB_step a2).wf w2
          have l3 := sh (commitB_step a2) (commitB_shp a2)
          have x3 := (commitB_exc a2).trans he
          generalize commitB a2 = a3 at i3 c3 m1 m2 w3 l3 x3 hx hd ⊢
          have w4 := wfgo .users a3 w3 trivial
          have c13 := (c1.trans c2).trans c3
          have l13 := tr hcl (tr hcl l1 l2) l3
          have hpre : PreI g (.users : T V X) a3 := ⟨i3, c13.hf hF, m1, f3, _, m2, ⟨m3.trans k4.1, m4.trans k4.2.1, m5.trans k4.2.2⟩, m6⟩
          by_cases he : (go g n .users a3).exc = true
          · rw [ite_eq_left he] at hd ⊢
            exact (ih .users a3 w3 trivial hpre x3 he hd).after hcl c13.fresh l13
          · rw [ite_eq_right he] at hx hd ⊢
            have he : (go g n .users a3).exc = false := by simpa using he
            obtain ⟨⟨i4, c4, n1, n2⟩, l4⟩ := fst .users a3 w3 trivial hpre he
            obtain ⟨f4, n3, n4, n5, n6⟩ := n2 _ _ m2
            generalize go g n .users a3 = a4 at i4 c4 n1 n3 w4 l4 he hx hd ⊢
            obtain ⟨i5, c5⟩ := tail_inv (T := Non) n3 n6 n5 n4.2.1 n4.2.2 n4.1 i4
            have w5 := (tail_step a4).wf w4
            have hto : a4.frames.tail = st.frames := by rw [n3]; rfl
            rw [hto] at hx hd w5 ⊢
            have c15 := (c13.trans c4).trans c5
            exact (ih .flush _ w5 trivial ⟨i5, c15.hf hF⟩ he hx hd).after hcl c15.fresh (tr hcl (tr hcl l13 l4) (q (b := { a4 with frames := st.frames }) rfl rfl))
    | loop =>
      obtain ⟨i, hF, f, fs, hf, hE⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx hd ⊢
      split at hx
      · exact (no rfl hx).elim
      rename_i f' fs' hf'
      rw [hf] at hf'; cases hf'
      split at hd
      · rename_i h; rw [hf] at h; cases h
      rename_i f' fs' hf'
      rw [hf] at hf'; cases hf'
      split at hx
      · rename_i hc
        rw [ite_eq_left hc] at hd ⊢
        split at hx
        · rename_i hl
          rw [ite_eq_left hl]
          exact raise_xp i (fun _ => id) rfl (.refl st) hcl
        · rename_i hl
          rw [ite_eq_right hl] at hd ⊢
          have u : UpV g.x Non st { st with count := st.count + 1 } := .of' i.vl (by apply up_q <;> rfl) rfl ⟨rfl, rfl⟩
          obtain ⟨i1, r1, s1, f1⟩ := resolveL_inv (g := g) st.sched { st with count := st.count + 1 } rfl (u.up.ctx.cn.hf hF) (by show st.frames ≠ []; rw [hf]; simp) (u.inv i)
          have w1 := (resolveL_step st.sched { st with count := st.count + 1 }).wf (u.up.sh.next ▸ wf_q w rfl rfl rfl)
          have c1 := u.up.ctx.cn.trans (r1.cn (T := Non))
          obtain ⟨f', k1, k2, _⟩ := r1.fr f fs hf
          have l1 := tr hcl (q (a := st) (b := { st with count := st.count + 1 }) rfl rfl) (sh (resolveL_step st.sched { st with count := st.count + 1 }) (resolveL_shp _ _))
          have x1 : (resolveL st.sched { st with count := st.count + 1 }).exc = false := (resolveL_exc ..).trans h0
          generalize resolveL st.sched { st with count := st.count + 1 } = a1 at i1 c1 k1 w1 l1 x1 hx hd ⊢
          have w2 := wfgo .trav a1 w1 trivial
          by_cases he : (go g n .trav a1).exc = true
          · rw [ite_eq_left he] at hd ⊢
            exact (ih .trav a1 w1 trivial ⟨i1, c1.hf hF⟩ x1 he hd).after hcl c1.fresh l1
          · rw [ite_eq_right he] at hx hd ⊢
            have he : (go g n .trav a1).exc = false := by simpa using he
            obtain ⟨⟨i2, c2, h2⟩, l2⟩ := fst .trav a1 w1 trivial ⟨i1, c1.hf hF⟩ he
            obtain ⟨f2, m1, m2, m3⟩ := h2 _ _ k1
            generalize go g n .trav a1 = a2 at i2 c2 m1 w2 l2 he hx hd ⊢
            obtain ⟨i3, c3, f3, n1, n2, n3, n4, n5⟩ := recollect_inv (T := Non) m1 i2
            have w3 := (recollect_step a2).wf w2
            have l3 := sh (recollect_step a2) (recollect_shp a2)
            have x3 := (recollect_exc a2).trans he
            generalize recollect a2 = a3 at i3 c3 n1 w3 l3 x3 hx hd ⊢
            have c13 := (c1.trans c2).trans c3
            exact (ih .loop a3 w3 trivial ⟨i3, c13.hf hF, f3, fs, n1, n3.trans m3.1, n4.trans m3.2.1, n5.trans m3.2.2⟩ x3 hx hd).after hcl c13.fresh (tr hcl (tr hcl l1 l2) l3)
      · exact (no rfl hx).elim
    | evals l =>
      have i : Inv g.x Non Non Non st := hi
      have hcl := i.tree.cl
      cases l with
      | nil => unfold go at hx; exact (no rfl hx).elim
      | cons q' l =>
        unfold go at hx hd ⊢
        split at hx
        · rename_i hl; rw [ite_eq_left hl] at hd ⊢; exact ih (.evals l) st w trivial i h0 hx hd
        · rename_i hl
          rw [ite_eq_right hl] at hd ⊢
          dsimp only at hx hd ⊢
          have wv := wfgo (.spawn q'.1 q'.2) st w trivial
          have hs := evals_pre g i hl
          by_cases he : (go g n (.spawn q'.1 q'.2) st).exc = true
          · rw [ite_eq_left he] at hd ⊢
            exact ih _ st w trivial hs h0 he hd
          · rw [ite_eq_right he] at hx hd ⊢
            have he : (go g n (.spawn q'.1 q'.2) st).exc = false := by simpa using he
            obtain ⟨⟨i1, c1⟩, l1⟩ := fst (.spawn q'.1 q'.2) st w trivial hs he
            exact (ih (.evals l) _ wv trivial i1 he hx hd).after hcl c1.fresh l1
    | trav =>
      obtain ⟨i, hF⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx hd ⊢
      dsimp only at hx hd ⊢
      have wv := wfgo (.evals (g.evals st)) st w trivial
      by_cases he : (go g n (.evals (g.evals st)) st).exc = true
      · rw [ite_eq_left he] at hd ⊢
        exact ih _ st w trivial i h0 he hd
      · rw [ite_eq_right he] at hx hd ⊢
        have he : (go g n (.evals (g.evals st)) st).exc = false := by simpa using he
        obtain ⟨⟨i1, c1⟩, l1⟩ := fst (.evals (g.evals st)) st w trivial i he
        exact (ih .trav1 _ wv trivial ⟨i1, c1.cn.hf hF⟩ he hx hd).after hcl c1.fresh l1
    | users =>
      obtain ⟨i, hF, hco, f, fs, hf, hE, hU⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx hd ⊢
      dsimp only at hx hd ⊢
      have wv := wfgo (.evals (g.evals st)) st w trivial
      by_cases he : (go g n (.evals (g.evals st)) st).exc = true
      · rw [ite_eq_left he] at hd ⊢
        exact ih _ st w trivial i h0 he hd
      · rw [ite_eq_right he] at hx hd ⊢
        have he : (go g n (.evals (g.evals st)) st).exc = false := by simpa using he
        obtain ⟨⟨i1, c1⟩, l1⟩ := fst (.evals (g.evals st)) st w trivial i he
        obtain ⟨f1, m1, _, m3, m4, m5, m6⟩ := c1.fx.head hf
        exact (ih .users1 _ wv trivial
          ⟨i1, c1.cn.hf hF, c1.coll hco, f1, fs, m1, ⟨m3.trans hE.1, m4.trans hE.2.1, m5.trans hE.2.2⟩, (m6 hco).trans hU⟩ he hx hd).after hcl c1.fresh l1
    | trav1 =>
      obtain ⟨i, hF⟩ := hi
      have hcl := i.tree.cl
      have hh := And.intro hx hd
      clear hx hd
      unfold go at hh ⊢
      split at hh
      · exact (no rfl hh.1).elim
      · rename_i f fs hf
        have rest : ∀ a : TS V X R, WF a → Inv g.x Non Non Non a → Cn Non st a → Lf Non st a → a.exc = false → (go g n .trav a).exc = true → (go g n .trav a).dry = false → Xp g st (go g n .trav a) :=
          fun a wa ia ca la h1 h2 h3 => (ih .trav a wa trivial ⟨ia, ca.hf hF⟩ h1 h2 h3).after hcl ca.fresh la
        split at hh
        · rename_i p seen rs ht
          split at hh
          · rename_i hnone
            obtain ⟨hx, hd⟩ := hh
            have k := walk_inv (g := g) (T := Non) (H' := Non) (Z := Non) (cl := none) (f' := { f with todo := rs }) hf i (fun _ h => by cases h) rfl rfl
              (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun q hq x hk hx => by
                rw [ht] at hq
                rcases List.mem_cons.mp hq with hq | hq
                · subst hq
                  obtain ⟨_, q, h1, h2⟩ := hk
                  obtain ⟨r, h3, h4⟩ := shp_inv h1
                  rw [h3] at hnone
                  have := List.find?_eq_none.mp hnone x (by rw [← h4] at h2; exact h2)
                  exact absurd (by simpa using this) hx
                · exact .inr ⟨q, hq, rfl, hx⟩)
              (fun _ h => h.elim) (fun _ h => h.elim) (fun x h => by cases h)
            exact rest _ ((fr_step hf (by exact fun _ h => h)).wf w) k.1 k.2.1 (sh (fr_step hf (by exact fun _ h => h)) rfl) h0 hx hd
          · rename_i c hsome
            obtain ⟨hx, hd⟩ := hh
            dsimp only at hx hd ⊢
            have hc : ∃ q, st.shp p = some q ∧ c ∈ q.kids := by
              have := List.mem_of_find?_eq_some hsome
              cases hr : st.effs p with
              | none => rw [hr] at this; cases this
              | some r => rw [hr] at this; exact ⟨_, shp_some hr, this⟩
            have wv := wfgo (.visit c) st w trivial
            have hpre : PreI g (.visit c) st := ⟨i, hF, f, fs, p, seen, rs, hf, ht, hc⟩
            by_cases he : (go g n (.visit c) st).exc = true
            · rw [ite_eq_left he] at hd ⊢
              exact ih _ st w trivial hpre h0 he hd
            · rw [ite_eq_right he] at hx hd ⊢
              have he : (go g n (.visit c) st).exc = false := by simpa using he
              obtain ⟨⟨i2, c2, _⟩, l2⟩ := fst (.visit c) st w trivial hpre he
              exact rest _ wv i2 c2 l2 he hx hd
        · rename_i ht
          have root : ∀ r, r ∈ f.roots ∨ r ∈ f.nested → ∃ q, st.effs r = some q ∧ q.k = .root := by
            intro r hr
            obtain ⟨s, h1, h2⟩ := (i.bat.u8 f (by simp [hf])).2 r hr
            obtain ⟨q, h3, rfl⟩ := shp_inv h1
            exact ⟨q, h3, h2⟩
          have go1 : ∀ (r : Nat) (rs ns : List Nat), (r ∈ f.roots ∨ r ∈ f.nested) → (∀ x, x ∈ rs ∨ x ∈ ns → x ∈ f.roots ∨ x ∈ f.nested) → (∀ x, x ∈ f.roots ∨ x ∈ f.nested → (x ∈ rs ∨ x ∈ ns) ∨ x = r) →
              let b : TS V X R := upE r (fun q => { q with st := .clean, left := none }) { st with frames := { f with roots := rs, nested := ns, todo := [(r, [])] } :: fs }
              Inv g.x Non Non Non b ∧ Cn Non st b ∧ b.frames = { f with roots := rs, nested := ns, todo := [(r, [])] } :: fs := by
            intro r rs ns hr h1 h2
            exact walk_inv (g := g) (T := Non) (H' := Non) (Z := fun x => x = r) (cl := some r) (f' := { f with roots := rs, nested := ns, todo := [(r, [])] }) hf i
              (fun x h => by cases h; obtain ⟨q, k1, k2⟩ := root r hr; exact ⟨q, k1, by rw [k2]; rfl⟩) rfl rfl h1 (fun _ h => h) h2
              (fun q hq => by rw [ht] at hq; cases hq) (fun x h _ => .inl (by rw [h])) (fun x h _ _ y _ => ⟨_, List.mem_cons_self .., h.symm, by simp⟩)
              (fun x h y _ => ⟨_, List.mem_cons_self .., Option.some.inj h, by simp⟩)
          split at hh
          · rename_i r rs hro
            obtain ⟨hx, hd⟩ := hh
            have k := go1 r rs f.nested (.inl (by rw [hro]; simp)) (fun x h => h.imp (fun h => by rw [hro]; exact List.mem_cons_of_mem _ h) id)
              (fun x h => by
                rcases h with h | h
                · rw [hro] at h; rcases List.mem_cons.mp h with h | h
                  · exact .inr h
                  · exact .inl (.inl h)
                · exact .inl (.inr h))
            exact rest _ (((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)).wf w) k.1 k.2.1 (sh ((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)) (clean_shp _ _)) ((upE_exc ..).trans h0) hx hd
          · rename_i r rs hro hne
            have mem : ∀ x, x ∈ f.roots ∨ x ∈ f.nested → (x ∈ f.roots ∨ x ∈ rs) ∨ x = r := fun x h => by
              rcases h with h | h
              · exact .inl (.inl h)
              · rw [hne] at h; rcases List.mem_cons.mp h with h | h
                · exact .inr h
                · exact .inl (.inr h)
            have mem2 : ∀ x, x ∈ f.roots ∨ x ∈ rs → x ∈ f.roots ∨ x ∈ f.nested := fun x h => h.imp id (fun h => by rw [hne]; exact List.mem_cons_of_mem _ h)
            split at hh
            · rename_i hc
              obtain ⟨hx, hd⟩ := hh
              rw [ite_eq_left hc]
              have k := go1 r f.roots rs (.inr (by rw [hne]; simp)) mem2 mem
              exact rest _ (((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)).wf w) k.1 k.2.1 (sh ((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)) (clean_shp _ _)) ((upE_exc ..).trans h0) hx hd
            · rename_i hc
              obtain ⟨hx, hd⟩ := hh
              rw [ite_eq_right hc]
              obtain ⟨q, hq1, hq2⟩ := root r (.inr (by rw [hne]; simp))
              have hno : Open st.shp r → ¬ NC st r := fun o hn => by
                obtain ⟨q', k1, k2, _⟩ := eff_open o
                exact hc (by rw [liveB_iff.mpr ⟨q', k1, k2⟩, nsB_iff.mpr hn.ns]; rfl)
              have k := walk_inv (g := g) (T := Non) (H' := Non) (Z := fun x => x = r) (cl := none) (f' := { f with nested := rs }) hf i (fun _ h => by cases h) rfl rfl
                mem2 (fun _ h => h) mem (fun q hq => by rw [ht] at hq; cases hq) (fun x h o => .inr (.inr (.inl (by subst h; exact hno o))))
                (fun x h o hn => by subst h; exact absurd (hn ((ne_br_root hq1).mpr (by rw [hq2]; rfl))) (hno o)) (fun x h => by cases h)
              exact rest _ ((fr_step hf (by exact fun _ h => h)).wf w) k.1 k.2.1 (sh (fr_step hf (by exact fun _ h => h)) rfl) h0 hx hd
          · exact (no rfl hh.1).elim
    | visit c =>
      obtain ⟨i, hF, f, fs, p, seen, rs, hf, ht, q0, hq0, hc0⟩ := hi
      have hcl := i.tree.cl
      have hen : enter c st = { st with frames := { f with todo := (c, []) :: (p, c :: seen) :: rs } :: fs } := by unfold enter upF; rw [hf]; dsimp only; rw [ht]; rfl
      have push : ∀ a : TS V X R, Step a (enter c a) := fun a => upF_step _ a (fun _ => rfl)
      unfold go at hx hd ⊢
      split at hx
      · exact (no (upF_exc ..) hx).elim
      · rename_i r hr
        rw [hr] at hd; dsimp only at hd
        split at hx
        · exact (no (upF_exc ..) hx).elim
        · rename_i h1
          rw [ite_eq_right h1] at hd ⊢
          split at hx
          · exact (no (upF_exc ..) hx).elim
          · rename_i h2
            rw [ite_eq_right h2] at hd ⊢
            split at hx
            · exact (no ((upE_exc ..).trans (upF_exc ..)) hx).elim
            · rename_i hb
              rw [ite_eq_right hb] at hd ⊢
              have hbr : ¬ Br st.shp c := fun h => hb ((ne_br_root hr).mp h)
              split at hx
              · exact (no ((upF_exc ..).trans (upF_exc ..)) hx).elim
              · rename_i hu
                rw [ite_eq_right hu] at hd ⊢
                dsimp only at hx hd ⊢
                have k := enter_inv (g := g) (T := Non) (H' := fun x => Non x ∨ x = c) (cl := none) (f' := { f with todo := (c, []) :: (p, c :: seen) :: rs }) hf ht
                  (fun x h => by cases h) rfl rfl rfl rfl rfl (fun _ h => h) (.inr (.inl (.inr rfl))) i
                dsimp only at k
                rw [← hen] at k
                have w1 := (push st).wf w
                have x1 : (enter c st).exc = false := (upF_exc ..).trans h0
                have l1 := sh (push st) (upF_shp (fun f => { f with todo := (c, []) :: see c f.todo }) st)
                have hr1 : (enter c st).effs c = some r := by rw [hen]; exact hr
                change Lf Non st (enter c st) at l1
                generalize enter c st = a1 at k w1 hr1 l1 x1 hx hd ⊢
                obtain ⟨i1, c1, _⟩ := k
                have hb' : r.k.br = false := by simpa using hb
                obtain ⟨c2, _, s2, _, _, i2, _⟩ := isDirty_inv (g := g) hg (T := Non) (H := Non) hr1 hb' i1
                have w2 := (isDirty_step g c a1).wf w1
                have l2 := sh (isDirty_step g c a1) (isDirty_shp c a1)
                have x2 := (isDirty_exc g c a1).trans x1
                split at hx
                · rename_i hd'
                  rw [ite_eq_left hd'] at hd ⊢
                  have hpre : Pre (.runE c : T V X) (isDirty g c a1).2 := fun q hq => ⟨isDirty_back g hd', by
                    have := shp_some hq; rw [s2, shp_some hr1] at this
                    rw [show q.k = r.k from (congrArg Shp.k (Option.some.inj this)).symm]; exact hb'⟩
                  exact (ih (.runE c) _ w2 hpre ⟨i2.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ h => h.elim (fun h => h.elim) id), fun q hq hqc => by
                    rw [c2.fresh, c1.fresh] at hq
                    exact (i.tree.frs q hq).2.2 p q0 hq0 (by rw [hqc]; exact hc0)⟩ x2 hx hd).after hcl (c2.fresh.trans c1.fresh) (tr hcl l1 l2)
                · rw [x2] at hx; cases hx
    | users1 =>
      obtain ⟨i, hF, hco, f, fs, hf, hE, hU⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx hd ⊢
      split at hx
      · exact (no rfl hx).elim
      rename_i f' fs' hf'
      rw [hf] at hf'; cases hf'
      split at hd
      · rename_i h; rw [hf] at h; cases h
      rename_i f' fs' hf'
      rw [hf] at hf'; cases hf'
      split at hx
      · exact (no rfl hx).elim
      · rename_i e es he
        rw [he] at hd; dsimp only at hd
        obtain ⟨i1, c1⟩ := popE_inv (T := Non) hf he i
        obtain ⟨r, hr, hk⟩ := w.us f (by simp [hf]) e (by simp [he])
        have w1 : WF { st with frames := { f with effs := es } :: fs } := (fr_step hf (fun x hx => by rw [he]; exact List.mem_cons_of_mem _ hx)).wf w
        have rest : ∀ a : TS V X R, WF a → Inv g.x Non Non Non a → Cn Non st a → Lf Non st a → (a.coll = false ∧ ∃ f', a.frames = f' :: fs ∧ Emp f' ∧ f'.ups = []) → a.exc = false →
            (go g n .users a).exc = true → (go g n .users a).dry = false → Xp g st (go g n .users a) := by
          rintro a wa ia ca la ⟨ha, f', k1, k2, k3⟩ h1 h2 h3
          exact (ih .users a wa trivial ⟨ia, ca.hf hF, ha, f', fs, k1, k2, k3⟩ h1 h2 h3).after hcl ca.fresh la
        have l1 : Lf Non st { st with frames := { f with effs := es } :: fs } := q rfl rfl
        have x1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).exc = false := h0
        have hr1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).effs e = some r := hr
        have hf1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).frames = { f with effs := es } :: fs := rfl
        have hco1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).coll = false := hco
        have hE1 : Emp { f with effs := es } := hE
        have hU1 : ({ f with effs := es } : Pf).ups = [] := hU
        generalize ({ f with effs := es } : Pf) = f' at hf1 hE1 hU1 i1 c1 w1 hr1 hco1 l1 x1 hx hd ⊢
        generalize hs1 : ({ st with frames := f' :: fs } : TS V X R) = a1 at i1 c1 w1 hr1 hf1 hco1 l1 x1 hx hd ⊢
        have hsh1 : a1.shp = st.shp := by rw [← hs1]; rfl
        have carry : ∀ a : TS V X R, Ctx Non a1 a → a.coll = false ∧ ∃ f2, a.frames = f2 :: fs ∧ Emp f2 ∧ f2.ups = [] := by
          intro a c
          obtain ⟨f2, m1, _, m3, m4, m5, m6⟩ := c.fx.head hf1
          exact ⟨c.coll hco1, f2, m1, ⟨m3.trans hE1.1, m4.trans hE1.2.1, m5.trans hE1.2.2⟩, (m6 hco1).trans hU1⟩
        split at hx
        · rename_i hl
          rw [ite_eq_left hl] at hd ⊢
          dsimp only at hx hd ⊢
          have hb : r.k.br = false := by rw [hk]; rfl
          obtain ⟨c2, _, s2, _, _, i2, j2⟩ := isDirty_inv (g := g) hg (T := Non) (H := Non) hr1 hb (i1.weak (H' := fun x => Non x ∨ x = e) (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ => .inr))
          have w2 := (isDirty_step g e a1).wf w1
          have l2 := tr hcl l1 (sh (isDirty_step g e a1) (isDirty_shp e a1))
          have x2 := (isDirty_exc g e a1).trans x1
          split at hx
          · rename_i hd'
            rw [ite_eq_left hd'] at hd ⊢
            have hpre : Pre (.runE e : T V X) (isDirty g e a1).2 := fun q hq => ⟨isDirty_back g hd', by
              have := shp_some hq; rw [s2, shp_some hr1] at this
              rw [show q.k = r.k from (congrArg Shp.k (Option.some.inj this)).symm]; exact hb⟩
            have w3 := wfgo (.runE e) _ w2 hpre
            have hpi : PreI g (.runE e : T V X) (isDirty g e a1).2 := ⟨i2.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ h => h.elim (fun h => h.elim) id), fun q hq hqc => by
              rw [c2.fresh, c1.fresh] at hq
              obtain ⟨_, ⟨s, k1, _, k2⟩, _⟩ := i.tree.frs q hq
              rw [hqc, shp_some hr] at k1; cases k1; exact k2 hk⟩
            by_cases hex : (go g n (.runE e) (isDirty g e a1).2).exc = true
            · rw [ite_eq_left hex] at hd ⊢
              exact (ih (.runE e) _ w2 hpre hpi x2 hex hd).after hcl (c2.fresh.trans c1.fresh) l2
            · rw [ite_eq_right hex] at hx hd ⊢
              have hex : (go g n (.runE e) (isDirty g e a1).2).exc = false := by simpa using hex
              obtain ⟨⟨i3, c3⟩, l3⟩ := fst (.runE e) _ w2 hpre hpi hex
              have c := c2.trans c3
              exact rest _ w3 i3 (c1.trans c.cn) (tr hcl l2 l3) (carry _ c) hex hx hd
          · rename_i hd'
            rw [ite_eq_right hd'] at hd ⊢
            exact rest _ w2 (j2 (by simpa using hd')) (c1.trans c2.cn) l2 (carry _ c2) x2 hx hd
        · rename_i hl
          rw [ite_eq_right hl] at hd ⊢
          refine rest a1 w1 (i1.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun x o _ h => ?_)) c1 l1 (carry _ (.refl _ _)) x1 hx hd
          have h : x = e := h
          subst h; rw [hsh1] at o
          obtain ⟨q, k1, k2, k3⟩ := eff_open o
          rw [hr] at k1; cases k1
          exact hl (by rw [liveB_iff.mpr ⟨r, hr, k2⟩, hr]; simp [k3 (by rw [hk]; simp)])

end

end SvelteReactivity.Pkg07Reactivity14
