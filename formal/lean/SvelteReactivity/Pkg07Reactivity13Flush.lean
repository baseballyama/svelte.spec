/-
  Annex D.1, package 07-reactivity-13: every task of the machine keeps the invariant; the parts of a flush.

  Clause references: sec-flush, sec-flushbatch, sec-processbatch, sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.Pkg07Reactivity13GoInv

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)

variable {V X R : Type}

section
variable [Inhabited V] [DecidableEq V] [Keep V X] {g : G V X R}

theorem eff_open {st : TS V X R} {x : Nat} (o : Open st.shp x) : ∃ r, st.effs x = some r ∧ r.dead = false ∧ (r.k ≠ .root → r.inert = false) := by
  cases o with
  | root h1 h2 h3 => obtain ⟨r, k1, rfl⟩ := shp_inv h1; exact ⟨r, k1, h2, fun h => absurd h3 h⟩
  | sub h1 h2 h3 h4 _ _ => obtain ⟨r, k1, rfl⟩ := shp_inv h1; exact ⟨r, k1, h2, fun _ => h4⟩

theorem ne_br_root {st : TS V X R} {x : Nat} {r : Ef V X} (hr : st.effs x = some r) : Br st.shp x ↔ r.k.br = true :=
  ⟨fun ⟨s, h1, h2⟩ => by rw [shp_some hr] at h1; cases h1; exact h2, fun h => ⟨_, shp_some hr, h⟩⟩

theorem nc_iff {st : TS V X R} {x : Nat} {r : Ef V X} (hr : st.effs x = some r) : NC st x ↔ r.st ≠ .clean :=
  ⟨fun ⟨s, h1, h2⟩ => by rw [hr] at h1; cases h1; exact h2, fun h => ⟨_, hr, h⟩⟩

/-- The traversal passes over a child that is clean, paused or does not exist (step 2.b of sec-traverseeffecttree). -/
theorem pass_inv {T : Nat → Prop} {c p : Nat} {seen : List Nat} {rest : List (Nat × List Nat)} {f : Pf} {fs : List Pf} {st : TS V X R} (hf : st.frames = f :: fs)
    (ht : f.todo = (p, seen) :: rest) (hc : ∀ r, st.effs c = some r → r.k ≠ .root → r.dead = false → r.inert = true ∨ (r.k.br = true ∧ r.st = .clean)) (i : Inv g.x Non Non Non st) :
    Inv g.x Non Non Non (pass c st) ∧ Cn T st (pass c st) ∧ ∃ f', (pass c st).frames = f' :: fs ∧ f'.b = f.b := by
  have hp : pass c st = { st with frames := { f with todo := (p, c :: seen) :: rest } :: fs } := by unfold pass upF; rw [hf]; dsimp only; rw [ht]; rfl
  have hno : ∀ x, x = c ∧ NonR st.shp c → Open st.shp x → (Br st.shp x → NC st x) → False := by
    rintro x ⟨hx, s, h1, h2⟩ o hn
    subst hx
    obtain ⟨r, k1, k2, k3⟩ := eff_open o
    rw [shp_some k1] at h1; cases h1
    rcases hc r k1 h2 k2 with h | ⟨h, h'⟩
    · rw [k3 h2] at h; cases h
    · exact (nc_iff k1).mp (hn ((ne_br_root k1).mpr h)) h'
  have k := walk_inv (g := g) (T := T) (H' := Non) (Z := fun x => x = c ∧ NonR st.shp c) (cl := none) (f' := { f with todo := (p, c :: seen) :: rest }) hf i (fun _ h => by cases h) rfl rfl
    (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun q hq x hk hx => by
      rw [ht] at hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq
        by_cases hxc : x = c
        · subst hxc; obtain ⟨⟨s, h1, h2, _⟩, _⟩ := hk; exact .inl ⟨rfl, s, h1, h2⟩
        · exact .inr ⟨_, List.mem_cons_self .., rfl, by simp only [List.mem_cons, not_or]; exact ⟨hxc, hx⟩⟩
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, rfl, hx⟩)
    (fun x hx o => .inr (.inr (.inl (fun hn => hno x hx o (fun _ => hn))))) (fun x hx o hn => (hno x hx o hn).elim) (fun x h => by cases h)
  rw [hp]
  exact ⟨k.1, k.2.1, _, k.2.2, rfl⟩

/-- The traversal reaches a child (sec-traverseeffecttree) and enters it; `cl` tells whether its mark is removed now. -/
theorem enter_inv {T H' : Nat → Prop} {c p : Nat} {seen : List Nat} {rest : List (Nat × List Nat)} {f f' : Pf} {fs : List Pf} {cl : Option Nat} {st : TS V X R} (hf : st.frames = f :: fs)
    (ht : f.todo = (p, seen) :: rest) (hcl : ∀ r, cl = some r → r = c ∧ ∃ q, st.effs r = some q ∧ q.k.br = true)
    (h1 : f'.b = f.b) (h2 : f'.ups = f.ups) (h3 : f'.roots = f.roots) (h4 : f'.nested = f.nested) (h5 : f'.todo = (c, []) :: (p, c :: seen) :: rest) (h6 : ∀ x ∈ f.effs, x ∈ f'.effs)
    (hc : cl = some c ∨ H' c ∨ (¬ Br st.shp c ∧ c ∈ f'.effs)) (i : Inv g.x Non Non Non st) :
    let b := (match cl with | some r => upE r (fun q => { q with st := .clean, left := none }) { st with frames := f' :: fs } | none => { st with frames := f' :: fs } : TS V X R)
    Inv g.x Non Non H' b ∧ Cn T st b ∧ b.frames = f' :: fs := by
  have a1 : ∀ q ∈ f.todo, ∀ x, Kid st.shp q.1 x → x ∉ q.2 → x = c ∨ ∃ q' ∈ f'.todo, q'.1 = q.1 ∧ x ∉ q'.2 := by
    intro q hq x hk hx
    rw [ht] at hq; rw [h5]
    rcases List.mem_cons.mp hq with hq | hq
    · subst hq
      by_cases hxc : x = c
      · exact .inl hxc
      · exact .inr ⟨(p, c :: seen), by simp, rfl, by simp only [List.mem_cons, not_or]; exact ⟨hxc, hx⟩⟩
    · exact .inr ⟨q, by simp [hq], rfl, hx⟩
  have a2 : ∀ x, x = c → Open st.shp x → cl = some x ∨ H' x ∨ ¬ NC st x ∨ (¬ Br st.shp x ∧ x ∈ f'.effs) := by
    intro x hx o
    subst hx
    rcases hc with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  have K := walk_inv (g := g) (T := T) (H' := H') (Z := fun x => x = c) (cl := cl) (f' := f') hf i (fun r h => (hcl r h).2) h1 h2
    (fun _ h => by rw [h3, h4] at h; exact h) h6 (fun _ h => .inl (by rw [h3, h4]; exact h)) a1 a2
    (fun x hx _ _ y _ => ⟨_, by rw [h5]; exact List.mem_cons_self .., hx.symm, by simp⟩)
    (fun x h y _ => ⟨_, by rw [h5]; exact List.mem_cons_self .., (hcl x h).1.symm, by simp⟩)
  cases cl <;> exact K

end

section
variable [Inhabited V] [DecidableEq V] [Keep V X] (g : G V X R) (hg : g.x.Acyclic)
include hg

omit hg in
/-- The owner of a derived that is evaluated exists. -/
theorem evals_pre {q : Option Nat × Nat} {st : TS V X R} (i : Inv g.x Non Non Non st) (hl : ¬ q.1.any (fun p => !st.live p) = true) : PreI g (.spawn q.1 q.2) st := by
  refine ⟨i, fun p hp => ?_⟩
  rw [hp] at hl
  obtain ⟨r, hr, _⟩ := liveB_iff.mp (show st.live p = true by simpa using hl)
  exact i.vl.lt _ r hr

/-- Every task keeps the invariant, unless an exception propagates. -/
theorem go_inv : ∀ (n : Nat) (t : T V X) (st : TS V X R), WF st → Pre t st → PreI g t st → (go g n t st).exc = false → PostI g t st (go g n t st) := by
  intro n
  induction n with
  | zero => intro t st _ _ _ h; rw [fuel_exc] at h; cases h
  | succ n ih =>
    intro t st w hp hi hx
    have mono : ∀ (t : T V X) (a : TS V X R), WF a → Pre t a → (go g n t a).exc = false → a.exc = false := fun t a w hp h => live_of (go_good g n t a w hp).exc h
    have wfgo : ∀ (t : T V X) (a : TS V X R), WF a → Pre t a → WF (go g n t a) := fun t a w hp => (go_good g n t a w hp).wf
    cases t with
    | destroyE e => exact hi.elim
    | kill cs => exact hi.elim
    | runE e =>
      obtain ⟨i, hf⟩ := hi
      exact runE_inv (fun p st w k h => ih (.exec p) st w trivial k h) e st w i hf (fun r hr => (hp r hr).2) hx
    | spawn par t =>
      obtain ⟨i, hpar⟩ := hi
      exact spawn_inv (fun p st w k h => ih (.exec p) st w trivial k h) par t st w i hpar hx
    | exec p =>
      obtain ⟨i, e0, l0, hs⟩ := hi
      -- an elementary step, then the rest
      have next : ∀ (p' : P V X) (a' : TS V X R), WF a' → Inv g.x Non Non Non a' ∧ Ctx Non st a' → stkE a' = stkE st → (go g n (.exec p') a').exc = false →
          PostI g (.exec p) st (go g n (.exec p') a') := fun p' a' w' ⟨i', c'⟩ hs' h =>
        exec_pre i.tree c' hs' (ih (.exec p') a' w' trivial ⟨i', e0, l0, hs'.trans hs⟩ h)
      have up : ∀ a' : TS V X R, UpV g.x Non st a' → Inv g.x Non Non Non a' ∧ Ctx Non st a' := fun a' u => ⟨u.inv i, u.up.ctx⟩
      -- a task, then the rest
      have sub : ∀ (b : TS V X R) (q : P V X), WF b → (b.exc = false → (Inv g.x Non Non Non b ∧ Ctx Non st b) ∧ stkE b = stkE st) →
          (if b.exc = true then abrupt b else go g n (.exec q) b).exc = false → PostI g (.exec p) st (if b.exc = true then abrupt b else go g n (.exec q) b) := by
        intro b q wb hb h
        cases he : b.exc with
        | true => rw [he] at h; simp only [↓reduceIte] at h; rw [abrupt_exc] at h; cases h
        | false =>
          rw [he] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact next q b wb (hb he).1 (hb he).2 h
      unfold go at hx ⊢
      cases p with
      | ret td =>
        dsimp only at hx ⊢
        obtain ⟨f, fs, hst, hfe⟩ : ∃ f fs, st.stk = f :: fs ∧ f.e = e0 := by
          unfold stkE at hs
          cases hst : st.stk with
          | nil => rw [hst] at hs; cases hs
          | cons f fs => rw [hst] at hs; simp only [List.map_cons, List.cons.injEq] at hs; exact ⟨f, fs, rfl, hs.1⟩
        obtain ⟨k1, k2, k3⟩ := commit_post (g := g) td hst i
        refine ⟨k1, fun e l he => ?_⟩
        have : f.e = e := by rw [hs] at he; cases he; exact hfe
        subst this
        exact ⟨k2, fun _ => k3⟩
      | throw => dsimp only at hx; rw [abrupt_exc] at hx; cases hx
      | read s k => exact next _ _ ((rd_step g _ s st).wf w) (up _ (rd_up g hg _ s i.vl id)) (rd_step g _ s st).stk hx
      | readU s k => exact next _ _ ((rd_step g _ s st).wf w) (up _ (rd_up g hg _ s i.vl (fun h => by cases h))) (rd_step g _ s st).stk hx
      | write i' v nx => exact next _ _ ((wr_step g i' v st).wf w) (up _ (wr_up g i' v i.vl).1) (wr_step g i' v st).stk hx
      | assign j v nx => exact next _ _ ((asg_step g j v st).wf w) (up _ (asg_up g hg j v i.vl).1) (asg_step g j v st).stk hx
      | spawn t k =>
        have gg := go_good g n (.spawn st.act t) st w trivial
        exact sub _ _ gg.wf (fun h => ⟨ih (.spawn st.act t) st w trivial ⟨i, i.tree.act⟩ h, gg.stk (.inl h)⟩) hx
      | spawnAt p t k =>
        dsimp only at hx ⊢
        split at hx
        · rename_i hl
          rw [ite_eq_left hl]
          have gg := go_good g n (.spawn (some p) t) st w trivial
          refine sub _ _ gg.wf (fun h => ⟨ih (.spawn (some p) t) st w trivial ⟨i, fun q hq => ?_⟩ h, gg.stk (.inl h)⟩) hx
          cases hq; obtain ⟨r, hr, _⟩ := liveB_iff.mp hl; exact i.vl.lt _ r hr
        · rw [abrupt_exc] at hx; cases hx
      | flush nx =>
        have gg := go_good g n .fsync st w trivial
        exact sub _ _ gg.wf (fun h => ⟨⟨(ih .fsync st w trivial i h).1, (ih .fsync st w trivial i h).2.1⟩, gg.stk (.inl h)⟩) hx
      | destroy e nx =>
        have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
        have gg := go_good g n (.destroyE e) (emit (.ask e) st) (s.wf w) trivial
        refine sub _ _ gg.wf (fun h => ?_) hx
        have u : UpV g.x Non st (emit (.ask e) st) := .of' i.vl (emit_up (.ask e) st Non) rfl ⟨rfl, rfl⟩
        obtain ⟨k1, k2, _⟩ := (kill_inv g n).1 e _ Non Non Non Non (s.wf w) (u.inv i) (.inl h)
        exact ⟨⟨k1, u.up.ctx.trans k2⟩, (gg.stk (.inl h)).trans s.stk⟩
      | pause e nx => exact next _ _ ((pauseE_step e st).wf w) (pause_inv e i) (pauseE_step e st).stk hx
      | resume e nx => exact next _ _ ((resumeE_step e st).wf w) (resume_inv e i) (resumeE_step e st).stk hx
      | kids k => exact next _ _ w ⟨i, .refl _ _⟩ rfl hx
      | out v nx => exact next _ _ ((emit_step (.log v) (fun _ => rfl) st).wf w) (up _ (.of' i.vl (emit_up (.log v) st Non) rfl ⟨rfl, rfl⟩)) (emit_step (V := V) (.log v) (fun _ => rfl) st).stk hx
    | fsync =>
      have i : Inv g.x Non Non Non st := hi
      unfold go at hx ⊢
      split at hx
      · rename_i hc; rw [ite_eq_left hc]; exact ⟨i, .refl _ _, hc⟩
      · rename_i hc; rw [ite_eq_right hc]
        dsimp only at hx ⊢
        obtain ⟨i1, c1, h1⟩ := nfl_inv i
        by_cases he : (go g n .flush { st with nfl := st.nfl + 1 }).exc = true
        · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
        · rw [ite_eq_right he] at hx ⊢
          have he : (go g n .flush { st with nfl := st.nfl + 1 }).exc = false := by simpa using he
          obtain ⟨i2, c2, k1, k2, k3⟩ := ih .flush { st with nfl := st.nfl + 1 } (wf_q w rfl rfl rfl) trivial ⟨i1, h1⟩ he
          have c := c1.trans c2
          generalize go g n .flush { st with nfl := st.nfl + 1 } = b at i2 k1 k2 k3 c ⊢
          exact ⟨fend_inv k3 i2, ⟨.same k1, fun _ => rfl, c.fresh, c.nfl, c.next, c.ki, c.fq⟩, k3⟩
    | flush =>
      obtain ⟨i, hF⟩ := hi
      unfold go at hx ⊢
      split at hx
      · rename_i hc; exact ⟨i, .refl _ _, rfl, id, hc⟩
      · rename_i b hc
        dsimp only at hx ⊢
        obtain ⟨i1, c1, f1, _⟩ := openB_inv (T := Non) hc i
        have w1 := (openB_step b st).wf w
        generalize openB b st = a1 at i1 c1 f1 w1 hx ⊢
        have w2 := wfgo .loop a1 w1 trivial
        by_cases he : (go g n .loop a1).exc = true
        · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
        · rw [ite_eq_right he] at hx ⊢
          have he : (go g n .loop a1).exc = false := by simpa using he
          obtain ⟨i2, c2, k2⟩ := ih .loop a1 w1 trivial ⟨i1, c1.hf hF, _, _, f1, rfl, rfl, rfl⟩ he
          obtain ⟨f2, k3, _, k4, k5⟩ := k2 _ _ f1
          generalize go g n .loop a1 = a2 at i2 c2 k3 k5 w2 hx ⊢
          obtain ⟨i3, c3, m1, f3, m2, m3, m4, m5, m6⟩ := commitB_inv (T := Non) k3 k5 i2
          have w3 := (commitB_step a2).wf w2
          generalize commitB a2 = a3 at i3 c3 m1 m2 w3 hx ⊢
          have w4 := wfgo .users a3 w3 trivial
          have c13 := (c1.trans c2).trans c3
          by_cases he : (go g n .users a3).exc = true
          · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
          · rw [ite_eq_right he] at hx ⊢
            have he : (go g n .users a3).exc = false := by simpa using he
            obtain ⟨i4, c4, n1, n2⟩ := ih .users a3 w3 trivial ⟨i3, c13.hf hF, m1, f3, _, m2, ⟨m3.trans k4.1, m4.trans k4.2.1, m5.trans k4.2.2⟩, m6⟩ he
            obtain ⟨f4, n3, n4, n5, n6⟩ := n2 _ _ m2
            generalize go g n .users a3 = a4 at i4 c4 n1 n3 w4 hx ⊢
            obtain ⟨i5, c5⟩ := tail_inv (T := Non) n3 n6 n5 n4.2.1 n4.2.2 n4.1 i4
            have w5 := (tail_step a4).wf w4
            have hto : a4.frames.tail = st.frames := by rw [n3]; rfl
            rw [hto] at hx w5 ⊢
            have c15 := (c13.trans c4).trans c5
            obtain ⟨i6, c6, q1, q2, q3⟩ := ih .flush _ w5 trivial ⟨i5, c15.hf hF⟩ hx
            exact ⟨i6, c15.trans c6, q1, fun _ => q2 n1, q3⟩
    | loop =>
      obtain ⟨i, hF, f, fs, hf, hE⟩ := hi
      unfold go at hx ⊢
      split at hx
      · rename_i hf'; rw [hf] at hf'; cases hf'
      rename_i f' fs' hf'
      rw [hf] at hf'; cases hf'
      split at hx
      · rename_i hc
        rw [ite_eq_left hc]
        split at hx
        · cases hx
        · rename_i hl
          rw [ite_eq_right hl]
          have u : UpV g.x Non st { st with count := st.count + 1 } := .of' i.vl (by apply up_q <;> rfl) rfl ⟨rfl, rfl⟩
          have i0 := u.inv i
          have hF0 := u.up.ctx.cn.hf hF
          obtain ⟨i1, r1, s1, f1⟩ := resolveL_inv (g := g) st.sched { st with count := st.count + 1 } rfl hF0 (by show st.frames ≠ []; rw [hf]; simp) i0
          have w1 := (resolveL_step st.sched { st with count := st.count + 1 }).wf (u.up.sh.next ▸ wf_q w rfl rfl rfl)
          have c1 := u.up.ctx.cn.trans (r1.cn (T := Non))
          obtain ⟨f', k1, k2, _⟩ := r1.fr f fs hf
          generalize resolveL st.sched { st with count := st.count + 1 } = a1 at i1 c1 k1 w1 hx ⊢
          have w2 := wfgo .trav a1 w1 trivial
          by_cases he : (go g n .trav a1).exc = true
          · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
          · rw [ite_eq_right he] at hx ⊢
            have he : (go g n .trav a1).exc = false := by simpa using he
            obtain ⟨i2, c2, h2⟩ := ih .trav a1 w1 trivial ⟨i1, c1.hf hF⟩ he
            obtain ⟨f2, m1, m2, m3⟩ := h2 _ _ k1
            generalize go g n .trav a1 = a2 at i2 c2 m1 w2 hx ⊢
            obtain ⟨i3, c3, f3, n1, n2, n3, n4, n5⟩ := recollect_inv (T := Non) m1 i2
            have w3 := (recollect_step a2).wf w2
            generalize recollect a2 = a3 at i3 c3 n1 w3 hx ⊢
            have c13 := (c1.trans c2).trans c3
            obtain ⟨i4, c4, h4⟩ := ih .loop a3 w3 trivial ⟨i3, c13.hf hF, f3, fs, n1, n3.trans m3.1, n4.trans m3.2.1, n5.trans m3.2.2⟩ hx
            refine ⟨i4, c13.trans c4, fun q qs hq => ?_⟩
            rw [hf] at hq; cases hq
            obtain ⟨f4, q1, q2, q3, q4⟩ := h4 _ _ n1
            exact ⟨f4, q1, q2.trans (n2.trans (m2.trans k2)), q3, q4⟩
      · rename_i hc
        rw [ite_eq_right hc]
        refine ⟨i, .refl _ _, fun q qs hq => ⟨q, hq, rfl, ?_, ?_⟩⟩
        · rw [hf] at hq; cases hq; exact hE
        · rw [hf] at hq; cases hq
          by_cases h1 : st.cur = some f.b
          · exact .inr (Classical.byContradiction (fun h => hc ⟨h1, h⟩))
          · exact .inl h1
    | evals l =>
      have i : Inv g.x Non Non Non st := hi
      cases l with
      | nil => unfold go; exact ⟨i, .refl _ _⟩
      | cons q l =>
        unfold go at hx ⊢
        split at hx
        · rename_i hl; rw [ite_eq_left hl]; exact ih (.evals l) st w trivial i hx
        · rename_i hl
          rw [ite_eq_right hl]
          dsimp only at hx ⊢
          have wv := wfgo (.spawn q.1 q.2) st w trivial
          by_cases he : (go g n (.spawn q.1 q.2) st).exc = true
          · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
          · rw [ite_eq_right he] at hx ⊢
            obtain ⟨i1, c1⟩ := ih (.spawn q.1 q.2) st w trivial (evals_pre g i hl) (by simpa using he)
            obtain ⟨i2, c2⟩ := ih (.evals l) _ wv trivial i1 hx
            exact ⟨i2, c1.trans c2⟩
    | trav =>
      obtain ⟨i, hF⟩ := hi
      unfold go at hx ⊢
      dsimp only at hx ⊢
      have wv := wfgo (.evals (g.evals st)) st w trivial
      by_cases he : (go g n (.evals (g.evals st)) st).exc = true
      · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
      · rw [ite_eq_right he] at hx ⊢
        obtain ⟨i1, c1⟩ := ih (.evals (g.evals st)) st w trivial i (by simpa using he)
        obtain ⟨i2, c2, h2⟩ := ih .trav1 _ wv trivial ⟨i1, c1.cn.hf hF⟩ hx
        refine ⟨i2, c1.cn.trans c2, fun f fs hf => ?_⟩
        obtain ⟨f1, k1, k2, _⟩ := c1.fx.head hf
        obtain ⟨f2, m1, m2, m3⟩ := h2 _ _ k1
        exact ⟨f2, m1, m2.trans k2, m3⟩
    | users =>
      obtain ⟨i, hF, hco, f, fs, hf, hE, hU⟩ := hi
      unfold go at hx ⊢
      dsimp only at hx ⊢
      have wv := wfgo (.evals (g.evals st)) st w trivial
      by_cases he : (go g n (.evals (g.evals st)) st).exc = true
      · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
      · rw [ite_eq_right he] at hx ⊢
        obtain ⟨i1, c1⟩ := ih (.evals (g.evals st)) st w trivial i (by simpa using he)
        obtain ⟨f1, m1, _, m3, m4, m5, m6⟩ := c1.fx.head hf
        obtain ⟨i2, c2, h1, h2⟩ := ih .users1 _ wv trivial
          ⟨i1, c1.cn.hf hF, c1.coll hco, f1, fs, m1, ⟨m3.trans hE.1, m4.trans hE.2.1, m5.trans hE.2.2⟩, (m6 hco).trans hU⟩ hx
        exact ⟨i2, c1.cn.trans c2, h1, fun q qs hq => by rw [hf] at hq; cases hq; exact h2 _ _ m1⟩
    | trav1 =>
      obtain ⟨i, hF⟩ := hi
      unfold go at hx ⊢
      split at hx
      · rename_i hf; exact ⟨i, .refl _ _, fun f fs h => by rw [hf] at h; cases h⟩
      · rename_i f fs hf
        -- the rest of the traversal after one step
        have rest : ∀ a : TS V X R, WF a → Inv g.x Non Non Non a → Cn Non st a → (∃ f', a.frames = f' :: fs ∧ f'.b = f.b) → (go g n .trav a).exc = false → PostI g .trav1 st (go g n .trav a) := by
          rintro a wa ia ca ⟨f', k1, k2⟩ h
          obtain ⟨i2, c2, h2⟩ := ih .trav a wa trivial ⟨ia, ca.hf hF⟩ h
          refine ⟨i2, ca.trans c2, fun q qs hq => ?_⟩
          rw [hf] at hq; cases hq
          obtain ⟨f2, m1, m2, m3⟩ := h2 _ _ k1
          exact ⟨f2, m1, m2.trans k2, m3⟩
        split at hx
        · rename_i p seen rs ht
          split at hx
          · rename_i hnone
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
            exact rest _ ((fr_step hf (by exact fun _ h => h)).wf w) k.1 k.2.1 ⟨_, k.2.2, rfl⟩ hx
          · rename_i c hsome
            dsimp only at hx ⊢
            have hc : ∃ q, st.shp p = some q ∧ c ∈ q.kids := by
              have := List.mem_of_find?_eq_some hsome
              cases hr : st.effs p with
              | none => rw [hr] at this; cases this
              | some r => rw [hr] at this; exact ⟨_, shp_some hr, this⟩
            have wv := wfgo (.visit c) st w trivial
            by_cases he : (go g n (.visit c) st).exc = true
            · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
            · rw [ite_eq_right he] at hx ⊢
              have he : (go g n (.visit c) st).exc = false := by simpa using he
              obtain ⟨i2, c2, h2⟩ := ih (.visit c) st w trivial ⟨i, hF, f, fs, p, seen, rs, hf, ht, hc⟩ he
              exact rest _ wv i2 c2 (h2 _ _ hf) hx
        · rename_i ht
          have root : ∀ r, r ∈ f.roots ∨ r ∈ f.nested → ∃ q, st.effs r = some q ∧ q.k = .root := by
            intro r hr
            obtain ⟨s, h1, h2⟩ := (i.bat.u8 f (by simp [hf])).2 r hr
            obtain ⟨q, h3, rfl⟩ := shp_inv h1
            exact ⟨q, h3, h2⟩
          -- a root effect is traversed
          have go1 : ∀ (r : Nat) (rs ns : List Nat), (r ∈ f.roots ∨ r ∈ f.nested) → (∀ x, x ∈ rs ∨ x ∈ ns → x ∈ f.roots ∨ x ∈ f.nested) → (∀ x, x ∈ f.roots ∨ x ∈ f.nested → (x ∈ rs ∨ x ∈ ns) ∨ x = r) →
              let b : TS V X R := upE r (fun q => { q with st := .clean, left := none }) { st with frames := { f with roots := rs, nested := ns, todo := [(r, [])] } :: fs }
              Inv g.x Non Non Non b ∧ Cn Non st b ∧ b.frames = { f with roots := rs, nested := ns, todo := [(r, [])] } :: fs := by
            intro r rs ns hr h1 h2
            exact walk_inv (g := g) (T := Non) (H' := Non) (Z := fun x => x = r) (cl := some r) (f' := { f with roots := rs, nested := ns, todo := [(r, [])] }) hf i
              (fun x h => by cases h; obtain ⟨q, k1, k2⟩ := root r hr; exact ⟨q, k1, by rw [k2]; rfl⟩) rfl rfl h1 (fun _ h => h) h2
              (fun q hq => by rw [ht] at hq; cases hq) (fun x h _ => .inl (by rw [h])) (fun x h _ _ y _ => ⟨_, List.mem_cons_self .., h.symm, by simp⟩)
              (fun x h y _ => ⟨_, List.mem_cons_self .., Option.some.inj h, by simp⟩)
          split at hx
          · rename_i r rs hro
            have k := go1 r rs f.nested (.inl (by rw [hro]; simp)) (fun x h => h.imp (fun h => by rw [hro]; exact List.mem_cons_of_mem _ h) id)
              (fun x h => by
                rcases h with h | h
                · rw [hro] at h; rcases List.mem_cons.mp h with h | h
                  · exact .inr h
                  · exact .inl (.inl h)
                · exact .inl (.inr h))
            exact rest _ (((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)).wf w) k.1 k.2.1 ⟨_, k.2.2, rfl⟩ hx
          · rename_i r rs hro hne
            have mem : ∀ x, x ∈ f.roots ∨ x ∈ f.nested → (x ∈ f.roots ∨ x ∈ rs) ∨ x = r := fun x h => by
              rcases h with h | h
              · exact .inl (.inl h)
              · rw [hne] at h; rcases List.mem_cons.mp h with h | h
                · exact .inr h
                · exact .inl (.inr h)
            have mem2 : ∀ x, x ∈ f.roots ∨ x ∈ rs → x ∈ f.roots ∨ x ∈ f.nested := fun x h => h.imp id (fun h => by rw [hne]; exact List.mem_cons_of_mem _ h)
            split at hx
            · rename_i hc
              rw [ite_eq_left hc]
              have k := go1 r f.roots rs (.inr (by rw [hne]; simp)) mem2 mem
              exact rest _ (((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)).wf w) k.1 k.2.1 ⟨_, k.2.2, rfl⟩ hx
            · rename_i hc
              rw [ite_eq_right hc]
              obtain ⟨q, hq1, hq2⟩ := root r (.inr (by rw [hne]; simp))
              have hno : Open st.shp r → ¬ NC st r := fun o hn => by
                obtain ⟨q', k1, k2, _⟩ := eff_open o
                exact hc (by rw [liveB_iff.mpr ⟨q', k1, k2⟩, nsB_iff.mpr hn.ns]; rfl)
              have k := walk_inv (g := g) (T := Non) (H' := Non) (Z := fun x => x = r) (cl := none) (f' := { f with nested := rs }) hf i (fun _ h => by cases h) rfl rfl
                mem2 (fun _ h => h) mem (fun q hq => by rw [ht] at hq; cases hq) (fun x h o => .inr (.inr (.inl (by subst h; exact hno o))))
                (fun x h o hn => by subst h; exact absurd (hn ((ne_br_root hq1).mpr (by rw [hq2]; rfl))) (hno o)) (fun x h => by cases h)
              exact rest _ ((fr_step hf (by exact fun _ h => h)).wf w) k.1 k.2.1 ⟨_, k.2.2, rfl⟩ hx
          · rename_i h1 h2
            exact ⟨i, .refl _ _, fun q qs hq => by rw [hf] at hq; cases hq; exact ⟨f, hf, rfl, ht, h1, h2⟩⟩
    | visit c =>
      obtain ⟨i, hF, f, fs, p, seen, rs, hf, ht, q0, hq0, hc0⟩ := hi
      have done : ∀ b : TS V X R, Inv g.x Non Non Non b ∧ Cn Non st b ∧ (∃ f', b.frames = f' :: fs ∧ f'.b = f.b) → PostI g (.visit c) st b := by
        rintro b ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun q qs hq => by rw [hf] at hq; cases hq; exact h3⟩
      have hen : enter c st = { st with frames := { f with todo := (c, []) :: (p, c :: seen) :: rs } :: fs } := by unfold enter upF; rw [hf]; dsimp only; rw [ht]; rfl
      have push : ∀ a : TS V X R, Step a (enter c a) := fun a => upF_step _ a (fun _ => rfl)
      unfold go at hx ⊢
      split at hx
      · rename_i hr; exact done _ (pass_inv hf ht (fun r h => by rw [hr] at h; cases h) i)
      · rename_i r hr
        split at hx
        · rename_i h
          rw [ite_eq_left h]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact done _ (pass_inv hf ht (fun q hq _ _ => by rw [hr] at hq; cases hq; exact .inr h) i)
        · rename_i h1
          rw [ite_eq_right h1]
          split at hx
          · rename_i h
            rw [ite_eq_left h]
            exact done _ (pass_inv hf ht (fun q hq _ _ => by rw [hr] at hq; cases hq; exact .inl h) i)
          · rename_i h2
            rw [ite_eq_right h2]
            split at hx
            · rename_i hb
              rw [ite_eq_left hb, hen]
              have k := enter_inv (g := g) (T := Non) (H' := Non) (cl := some c) (f' := { f with todo := (c, []) :: (p, c :: seen) :: rs }) hf ht
                (fun x h => by cases h; exact ⟨rfl, r, hr, hb⟩) rfl rfl rfl rfl rfl (fun _ h => h) (.inl rfl) i
              exact done _ ⟨k.1, k.2.1, _, k.2.2, rfl⟩
            · rename_i hb
              rw [ite_eq_right hb]
              have hbr : ¬ Br st.shp c := fun h => hb ((ne_br_root hr).mp h)
              split at hx
              · rename_i hu
                rw [ite_eq_left hu, hen]
                have hup : upF (fun f => if f.effs.contains c then f else { f with effs := f.effs ++ [c] }) { st with frames := { f with todo := (c, []) :: (p, c :: seen) :: rs } :: fs } =
                    { st with frames := { f with todo := (c, []) :: (p, c :: seen) :: rs, effs := if f.effs.contains c then f.effs else f.effs ++ [c] } :: fs } := by
                  unfold upF; dsimp only; split <;> rfl
                rw [hup]
                have k := enter_inv (g := g) (T := Non) (H' := Non) (cl := none) (f' := { f with todo := (c, []) :: (p, c :: seen) :: rs, effs := if f.effs.contains c then f.effs else f.effs ++ [c] }) hf ht
                  (fun x h => by cases h) rfl rfl rfl rfl rfl (fun x h => by dsimp only; split; exact h; exact List.mem_append_left _ h)
                  (.inr (.inr ⟨hbr, by
                    dsimp only; split
                    · rename_i h; simpa using h
                    · simp⟩)) i
                exact done _ ⟨k.1, k.2.1, _, k.2.2, rfl⟩
              · rename_i hu
                rw [ite_eq_right hu]
                dsimp only at hx ⊢
                have k := enter_inv (g := g) (T := Non) (H' := fun x => Non x ∨ x = c) (cl := none) (f' := { f with todo := (c, []) :: (p, c :: seen) :: rs }) hf ht
                  (fun x h => by cases h) rfl rfl rfl rfl rfl (fun _ h => h) (.inr (.inl (.inr rfl))) i
                dsimp only at k
                rw [← hen] at k
                have w1 := (push st).wf w
                have hr1 : (enter c st).effs c = some r := by rw [hen]; exact hr
                have f1 : (enter c st).frames = { f with todo := (c, []) :: (p, c :: seen) :: rs } :: fs := by rw [hen]
                generalize enter c st = a1 at k w1 hr1 f1 hx ⊢
                obtain ⟨i1, c1, _⟩ := k
                have hb' : r.k.br = false := by simpa using hb
                obtain ⟨c2, _, s2, _, _, i2, j2⟩ := isDirty_inv (g := g) hg (T := Non) (H := Non) hr1 hb' i1
                have w2 := (isDirty_step g c a1).wf w1
                obtain ⟨f2, m1, m2, _⟩ := c2.fx.head f1
                split
                · rename_i hd
                  rw [ite_eq_left hd] at hx
                  have hpre : Pre (.runE c : T V X) (isDirty g c a1).2 := fun q hq => ⟨isDirty_back g hd, by
                    have := shp_some hq; rw [s2, shp_some hr1] at this
                    rw [show q.k = r.k from (congrArg Shp.k (Option.some.inj this)).symm]; exact hb'⟩
                  obtain ⟨i3, c3⟩ := ih (.runE c) _ w2 hpre ⟨i2.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ h => h.elim (fun h => h.elim) id), fun q hq hqc => by
                    rw [c2.fresh, c1.fresh] at hq
                    exact (i.tree.frs q hq).2.2 p q0 hq0 (by rw [hqc]; exact hc0)⟩ hx
                  obtain ⟨f3, n1, n2, _⟩ := c3.fx.head m1
                  exact done _ ⟨i3, (c1.trans c2.cn).trans c3.cn, f3, n1, n2.trans m2⟩
                · rename_i hd
                  exact done _ ⟨j2 (by simpa using hd), c1.trans c2.cn, f2, m1, m2⟩
    | users1 =>
      obtain ⟨i, hF, hco, f, fs, hf, hE, hU⟩ := hi
      unfold go at hx ⊢
      split at hx
      · rename_i hf'; rw [hf] at hf'; cases hf'
      rename_i f' fs' hf'
      rw [hf] at hf'; cases hf'
      split at hx
      · rename_i he
        exact ⟨i, .refl _ _, hco, fun q qs hq => by rw [hf] at hq; cases hq; exact ⟨f, hf, hE, hU, he⟩⟩
      · rename_i e es he
        obtain ⟨i1, c1⟩ := popE_inv (T := Non) hf he i
        obtain ⟨r, hr, hk⟩ := w.us f (by simp [hf]) e (by simp [he])
        have w1 : WF { st with frames := { f with effs := es } :: fs } := (fr_step hf (fun x hx => by rw [he]; exact List.mem_cons_of_mem _ hx)).wf w
        -- the rest of the list
        have rest : ∀ a : TS V X R, WF a → Inv g.x Non Non Non a → Cn Non st a → a.coll = false → (∃ f', a.frames = f' :: fs ∧ Emp f' ∧ f'.ups = []) → (go g n .users a).exc = false →
            PostI g .users1 st (go g n .users a) := by
          rintro a wa ia ca ha ⟨f', k1, k2, k3⟩ h
          obtain ⟨i2, c2, h1, h2⟩ := ih .users a wa trivial ⟨ia, ca.hf hF, ha, f', fs, k1, k2, k3⟩ h
          exact ⟨i2, ca.trans c2, h1, fun q qs hq => by rw [hf] at hq; cases hq; exact h2 _ _ k1⟩
        have hr1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).effs e = some r := hr
        have hf1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).frames = { f with effs := es } :: fs := rfl
        have hco1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).coll = false := hco
        have hE1 : Emp { f with effs := es } := hE
        have hU1 : ({ f with effs := es } : Pf).ups = [] := hU
        generalize ({ f with effs := es } : Pf) = f' at hf1 hE1 hU1 i1 c1 w1 hr1 hco1 hx ⊢
        generalize hs1 : ({ st with frames := f' :: fs } : TS V X R) = a1 at i1 c1 w1 hr1 hf1 hco1 hx ⊢
        have hsh1 : a1.shp = st.shp := by rw [← hs1]; rfl
        have carry : ∀ a : TS V X R, Ctx Non a1 a → a.coll = false ∧ ∃ f2, a.frames = f2 :: fs ∧ Emp f2 ∧ f2.ups = [] := by
          intro a c
          obtain ⟨f2, m1, _, m3, m4, m5, m6⟩ := c.fx.head hf1
          exact ⟨c.coll hco1, f2, m1, ⟨m3.trans hE1.1, m4.trans hE1.2.1, m5.trans hE1.2.2⟩, (m6 hco1).trans hU1⟩
        split at hx
        · rename_i hl
          rw [ite_eq_left hl]
          dsimp only at hx ⊢
          have hb : r.k.br = false := by rw [hk]; rfl
          obtain ⟨c2, _, s2, _, _, i2, j2⟩ := isDirty_inv (g := g) hg (T := Non) (H := Non) hr1 hb (i1.weak (H' := fun x => Non x ∨ x = e) (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ => .inr))
          have w2 := (isDirty_step g e a1).wf w1
          split at hx
          · rename_i hd
            rw [ite_eq_left hd]
            have hpre : Pre (.runE e : T V X) (isDirty g e a1).2 := fun q hq => ⟨isDirty_back g hd, by
              have := shp_some hq; rw [s2, shp_some hr1] at this
              rw [show q.k = r.k from (congrArg Shp.k (Option.some.inj this)).symm]; exact hb⟩
            have w3 := wfgo (.runE e) _ w2 hpre
            by_cases hex : (go g n (.runE e) (isDirty g e a1).2).exc = true
            · rw [ite_eq_left hex] at hx; rw [hx] at hex; cases hex
            · rw [ite_eq_right hex] at hx ⊢
              have hex : (go g n (.runE e) (isDirty g e a1).2).exc = false := by simpa using hex
              obtain ⟨i3, c3⟩ := ih (.runE e) _ w2 hpre ⟨i2.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ h => h.elim (fun h => h.elim) id), fun q hq hqc => by
                rw [c2.fresh, c1.fresh] at hq
                obtain ⟨_, ⟨s, k1, _, k2⟩, _⟩ := i.tree.frs q hq
                rw [hqc, shp_some hr] at k1; cases k1; exact k2 hk⟩ hex
              have c := c2.trans c3
              exact rest _ w3 i3 (c1.trans c.cn) (carry _ c).1 (carry _ c).2 hx
          · rename_i hd
            rw [ite_eq_right hd]
            exact rest _ w2 (j2 (by simpa using hd)) (c1.trans c2.cn) (carry _ c2).1 (carry _ c2).2 hx
        · rename_i hl
          rw [ite_eq_right hl]
          refine rest a1 w1 (i1.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun x o _ h => ?_)) c1 (carry _ (.refl _ _)).1 (carry _ (.refl _ _)).2 hx
          have h : x = e := h
          subst h; rw [hsh1] at o
          obtain ⟨q, k1, k2, k3⟩ := eff_open o
          rw [hr] at k1; cases k1
          exact hl (by rw [liveB_iff.mpr ⟨r, hr, k2⟩, hr]; simp [k3 (by rw [hk]; simp)])

end

end SvelteReactivity.Pkg07Reactivity13
