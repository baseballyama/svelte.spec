/-
  Annex D.1, package 07-reactivity-13: the invariant, the place of a new effect in the tree, pauses, and the steps of a
  flush: ResolveRoots, TraverseEffectTree, RunUserEffects, TraversalUpdates.

  Clause references: sec-createeffect, sec-pauseeffect, sec-resumeeffect, sec-flushbatch, sec-processbatch,
  sec-resolveroots, sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.Pkg07Reactivity13Run

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)

variable {V X R : Type}

section
variable [Inhabited V] [DecidableEq V] [Keep V X] {g : G V X R}

/-! ### Step 6 of CreateEffect -/

/-- Step 6.a of CreateEffect (sec-createeffect). -/
theorem attach_inv {E E' A H T : Nat → Prop} {par : Option Nat} {c : Nat} {s : Shp} {st : TS V X R} (i : Inv g.x E A H st) (hc : st.shp c = some s)
    (hp : s.k ≠ .root → s.parent = par) (hpl : ∀ p, par = some p → p < st.next) (hf : ∀ q ∈ st.fresh, q.1 ≠ c) (hE : ∀ x, E x → x = c ∨ E' x) :
    Inv g.x E' A H (attach par c st) ∧ Ctx T st (attach par c st) ∧ Sp st (attach par c st) := by
  cases par with
  | none =>
    refine ⟨i.weak (fun x s' h1 _ h3 h4 => (hE x h4).resolve_left (fun h => ?_)) (fun _ _ => id) (fun _ _ _ => id), .refl _ _, ?_⟩
    · subst h; rw [hc] at h1; cases h1
      obtain ⟨p, k⟩ := i.tree.top hc h3
      rw [hp h3] at k; cases k
    · exact ⟨fun x r hr => ⟨r, hr, rfl, fun _ => rfl, id, id, id, ⟨rfl, rfl⟩, rfl, rfl, fun _ h => h⟩, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some p =>
    have sp : Sp st (attach (some p) c st) := upE_kids_sp p (fun l => l ++ [c]) st
    obtain ⟨sp0, hsp0⟩ := (i.tree.lt p).mpr (hpl p rfl)
    obtain ⟨rp, hrp, rfl⟩ := shp_inv hsp0
    have hs : ∀ x, (attach (some p) c st).shp x = if x = p then some { rp.shp with kids := rp.kids ++ [c] } else st.shp x := by
      intro x; unfold attach; rw [upE_shp']; split
      · rw [hrp]; rfl
      · rfl
    have hkid : ∀ {q x}, Kid st.shp q x → Kid (attach (some p) c st).shp q x := by
      rintro q x ⟨⟨s0, h1, h2, h3⟩, s1, h4, h5⟩
      refine ⟨?_, ?_⟩
      · rw [hs]; split
        · rename_i h; subst h; rw [hsp0] at h1; cases h1; exact ⟨_, rfl, h2, h3⟩
        · exact ⟨s0, h1, h2, h3⟩
      · rw [hs]; split
        · rename_i h; subst h; rw [hsp0] at h4; cases h4; exact ⟨_, rfl, List.mem_append_left _ h5⟩
        · exact ⟨s1, h4, h5⟩
    have hold : ∀ {x s'}, (attach (some p) c st).shp x = some s' → ∃ s0, st.shp x = some s0 ∧ s'.k = s0.k ∧ s'.parent = s0.parent ∧ s'.dead = s0.dead ∧
        s'.own = s0.own ∧ s'.inert = s0.inert ∧ ∀ y ∈ s'.kids, y ∈ s0.kids ∨ (y = c ∧ x = p) := by
      intro x s' h
      rw [hs] at h; split at h
      · rename_i hx; subst hx; cases h
        exact ⟨_, hsp0, rfl, rfl, rfl, rfl, rfl, fun y hy => (List.mem_append.mp hy).imp id (fun h => ⟨List.mem_singleton.mp h, rfl⟩)⟩
      · exact ⟨s', h, rfl, rfl, rfl, rfl, rfl, fun _ h => .inl h⟩
    have hnew : ∀ {x s0}, st.shp x = some s0 → ∃ s', (attach (some p) c st).shp x = some s' ∧ s'.k = s0.k ∧ s'.parent = s0.parent := by
      intro x s0 h
      rw [hs]; split
      · rename_i hx; subst hx; rw [hsp0] at h; cases h; exact ⟨_, rfl, rfl, rfl⟩
      · exact ⟨s0, h, rfl, rfl⟩
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := i.tree
    refine ⟨⟨⟨fun x => ?_, fun {x s'} q h1 h2 => ?_, fun {x s'} h1 h2 => ?_, fun {q s' x} h1 h2 => ?_, fun {x s'} q h1 h2 h3 h4 => ?_, fun {x s'} h1 h2 => ?_, fun q hq => ?_, ?_, ?_⟩,
      sp.bat i.bat, sp.vl i.vl, sp.cov i.cov (fun _ _ _ h => .inl (hkid h)) (fun _ => id)⟩, sp.ctx, sp⟩
    · rw [sp.next, ← t1]
      exact ⟨fun ⟨_, h⟩ => let ⟨s0, h0, _⟩ := hold h; ⟨s0, h0⟩, fun ⟨_, h⟩ => let ⟨s0, h0, _⟩ := hnew h; ⟨s0, h0⟩⟩
    · obtain ⟨s0, k1, _, k3, _⟩ := hold h1; exact t2 k1 (k3 ▸ h2)
    · obtain ⟨s0, k1, k2, k3, _⟩ := hold h1; rw [k3]; exact t3 k1 (k2 ▸ h2)
    · obtain ⟨s0, k1, _, _, _, _, _, k7⟩ := hold h1
      rcases k7 x h2 with k | ⟨k, k'⟩
      · obtain ⟨s2, m1, m2⟩ := t4 k1 k
        obtain ⟨s3, n1, n2, n3⟩ := hnew m1
        exact ⟨s3, n1, fun hk => n3.trans (m2 (n2 ▸ hk))⟩
      · subst k; subst k'
        obtain ⟨s3, n1, n2, n3⟩ := hnew hc
        exact ⟨s3, n1, fun hk => n3.trans (hp (n2 ▸ hk))⟩
    · obtain ⟨s0, k1, k2, k3, k4, _⟩ := hold h1
      rcases t5 k1 (k4 ▸ h2) (k2 ▸ h3) (k3 ▸ h4) with m | m | m
      · exact .inl (hkid m)
      · exact .inr (.inl (by rw [sp.fresh]; exact m))
      · rcases hE x m with m | m
        · subst m
          rw [hc] at k1; cases k1
          have : some q = some p := h4.symm.trans (k3.trans (hp (k2 ▸ h3)))
          cases this
          exact .inl ⟨⟨s', h1, h3, h4⟩, { rp.shp with kids := rp.kids ++ [x] }, by rw [hs, ite_eq_left rfl], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
        · exact .inr (.inr m)
    · obtain ⟨s0, k1, _, _, _, k5, k6, _⟩ := hold h1; rw [k6]; exact t6 k1 (k5 ▸ h2)
    · rw [sp.fresh] at hq; rw [sp.nfl]
      obtain ⟨m1, ⟨s0, m2, m3⟩, m4⟩ := t7 q hq
      obtain ⟨s3, n1, n2, _⟩ := hnew m2
      refine ⟨m1, ⟨s3, n1, by rw [n2]; exact m3⟩, fun q' s' h h' => ?_⟩
      obtain ⟨s4, k1, _, _, _, _, _, k7⟩ := hold h
      rcases k7 _ h' with k | ⟨k, _⟩
      · exact m4 q' s4 k1 k
      · exact hf q hq k
    · rw [sp.act, sp.next]; exact t8
    · rw [sp.stk, sp.next]; exact t9

theorem climbs_mono {stop : Ef V X → Bool} {st : TS V X R} {c : Nat} : ∀ {n m x : Nat}, n ≤ m → climbs stop st c n x = true → climbs stop st c m x = true
  | 0, 0, _, _, h => h
  | 0, _ + 1, _, _, h => by unfold climbs at h ⊢; rw [h]; rfl
  | _ + 1, 0, _, hl, _ => absurd hl (by omega)
  | n + 1, m + 1, x, hl, h => by
    unfold climbs at h ⊢
    by_cases hx : x = c
    · simp [hx]
    · simp only [hx, decide_false, Bool.false_or] at h ⊢
      cases hr : st.effs x with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h; dsimp only at h ⊢
        simp only [Bool.and_eq_true] at h ⊢
        refine ⟨h.1, ?_⟩
        cases hp : r.parent with
        | none => rw [hp] at h; cases h.2
        | some p => rw [hp] at h; exact climbs_mono (Nat.le_of_succ_le_succ hl) h.2

/-- `climbs` finds every effect below `c`. -/
theorem climbs_below {E : Nat → Prop} {stop : Ef V X → Bool} {st : TS V X R} (t : Tree E st) (hs : ∀ r : Ef V X, r.k ≠ .root → stop r = false) {c x : Nat} (h : Below st.shp c x) :
    ∀ n, x ≤ n → climbs stop st c n x = true := by
  induction h with
  | refl => intro n _; cases n <;> simp [climbs]
  | sub h1 h2 h3 _ ih =>
    intro n hn
    obtain ⟨r, k1, rfl⟩ := shp_inv h1
    have hp := t.par h1 h3
    cases n with
    | zero => omega
    | succ n =>
      unfold climbs; rw [k1]; dsimp only
      rw [show r.parent = some _ from h3, hs r h2]
      simp [ih n (by omega)]

theorem climbs_root {st : TS V X R} {c : Nat} : ∀ {n x : Nat}, climbs (fun r => decide (r.k = .root)) st c n x = true → Below st.shp c x
  | 0, x, h => by unfold climbs at h; rw [show x = c by simpa using h]; exact .refl
  | n + 1, x, h => by
    unfold climbs at h
    by_cases hx : x = c
    · rw [hx]; exact .refl
    · simp only [hx, decide_false, Bool.false_or] at h
      cases hr : st.effs x with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h; dsimp only at h
        cases hp : r.parent with
        | none => rw [hp] at h; simp at h
        | some p =>
          rw [hp] at h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
          exact .sub (shp_some hr) h.1 hp (climbs_root h.2)

theorem region_below {st : TS V X R} {c x : Nat} (h : region st c x = true) : Below st.shp c x := climbs_root h

theorem scheduleE_shp (e : Nat) (s : St) (st : TS V X R) : (scheduleE e s st).shp = st.shp := by
  have h : (ensure st).shp = st.shp := by unfold ensure; split <;> rfl
  unfold scheduleE; generalize ensure st = a at h ⊢; dsimp only; split
  · exact h
  · exact (upE_shp (f := Ef.raiseTo (if decide (a.proc ≠ a.cur) && a.ar.isNone then St.maybe else s)) (fun _ => rfl) a).trans h

theorem Open.low {σ : Nat → Option Shp} {c x : Nat} (h : Below σ c x) : Open σ x → Open σ c := by
  induction h with
  | refl => exact id
  | sub h1 h2 h3 _ ih => exact fun o => ih (o.up h1 h2 h3)

theorem schedM_up {T : Nat → Prop} (P : TS V X R → Nat → Bool) (S : TS V X R → Nat → St) (hP : ∀ st x, P st x = true → NS st x ∧ NonR st.shp x ∧ S st x ≠ .clean) :
    ∀ (l : List Nat) (st : TS V X R), Vl g.x st →
      UpV g.x T st (l.foldl (fun s x => if P s x then scheduleE x (S s x) s else s) st)
  | [], _, h => .refl h
  | x :: l, st, h => by
    rw [List.foldl_cons]
    split
    · rename_i hp
      obtain ⟨h1, h2, h3⟩ := hP st x hp
      have u := (scheduleE_upv (T := T) x (S st x) h h3 h2 (fun hq => .inl (fun r hr => by
        cases hb : r.k.br with
        | true => rfl
        | false => obtain ⟨q, k1, k2⟩ := h1; rw [hr] at k1; cases k1; exact absurd (hq r hr hb).1 k2))).1
      exact u.trans (schedM_up P S hP l _ u.vl)
    · exact schedM_up P S hP l st h

/-- An effect of the list that satisfies the test at the start, and as long as marks are added, is scheduled. -/
theorem schedM_in {T : Nat → Prop} (P : TS V X R → Nat → Bool) (S : TS V X R → Nat → St) (hP : ∀ st x, P st x = true → NS st x ∧ NonR st.shp x ∧ S st x ≠ .clean)
    (hm : ∀ a b x, Up T a b → P a x = true → P b x = true) :
    ∀ (l : List Nat) (st : TS V X R), Vl g.x st → ∀ x ∈ l, P st x = true →
      InQ (l.foldl (fun s x => if P s x then scheduleE x (S s x) s else s) st) x
  | [], _, _, x, hx, _ => by cases hx
  | y :: l, st, h, x, hx, hp => by
    rw [List.foldl_cons]
    have key : ∀ z, P st z = true → UpV g.x T st (scheduleE z (S st z) st) ∧ InQ (scheduleE z (S st z) st) z := fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hP st z hz
      exact scheduleE_upv (T := T) z (S st z) h h3 h2 (fun hq => .inl (fun r hr => by
        cases hb : r.k.br with
        | true => rfl
        | false => obtain ⟨q, k1, k2⟩ := h1; rw [hr] at k1; cases k1; exact absurd (hq r hr hb).1 k2))
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx; rw [ite_eq_left hp]
      obtain ⟨u, q⟩ := key x hp
      have u2 := schedM_up (g := g) (T := T) P S hP l _ u.vl
      exact q.imp (u2.up.sq x) (u2.up.uq x)
    · split
      · rename_i hy
        obtain ⟨u, _⟩ := key y hy
        exact schedM_in P S hP hm l _ u.vl x hx (hm _ _ x u.up hp)
      · exact schedM_in P S hP hm l st h x hx hp

/-- A mark of an effect that is in a list covers it. -/
theorem due_or_que {A : Nat → Prop} {st : TS V X R} {x : Nat} (hq : InQ st x) (hn : NC st x) (hr : NonR st.shp x) : Due A st x ∨ (¬ Br st.shp x ∧ Que st x) := by
  obtain ⟨s, h1, h2⟩ := hr
  by_cases hb : Br st.shp x
  · obtain ⟨s', h3, h4⟩ := hb
    rw [h1] at h3; cases h3
    refine .inl (.base (.inr (.inr (.inr (.inr ⟨⟨s, h1, ?_⟩, hn, hq⟩)))))
    revert h2 h4; cases s.k <;> simp [EK.br]
  · exact .inr ⟨hb, .inl hq⟩

/-- Step 6.b of CreateEffect (sec-createeffect): the effects below the new effect that a flush during its first run did not
  reach are scheduled. -/
theorem resched_inv {A T : Nat → Prop} {c : Nat} {st : TS V X R} (i : Inv g.x Non A Non st) (hA : ∀ x, A x → Below st.shp c x) (hc : NonR st.shp c)
    (hq : ¬ Br st.shp c → NC st c → InQ st c) : Inv g.x Non Non Non (resched c st) ∧ Ctx T st (resched c st) := by
  -- the branch effects become clean
  generalize hm : ({ st with effs := fun x => (st.effs x).map (fun r => if r.k = .branch && region st c x then { r with st := .clean, left := none } else r) } : TS V X R) = m
  have hb : resched c st = ((List.range st.next).filter (fun x => decide (x ≠ c) && climbs (fun _ => false) st c x x)).foldl
      (fun s x => if (fun (s : TS V X R) x => (s.effs x).any (fun r => !r.k.br && !r.dead && decide (r.status ≠ .clean))) s x then
        scheduleE x ((fun (s : TS V X R) x => ((s.effs x).map (·.status)).getD .clean) s x) s else s) m := by
    rw [← hm]; unfold resched; dsimp only
    congr 1
    funext s x
    split
    · rename_i r h; simp only [h, Option.any_some, Option.map_some, Option.getD_some]
    · rename_i h; simp only [h, Option.any_none]; rfl
  rw [hb]
  have he : ∀ x, m.effs x = (st.effs x).map (fun r => if r.k = .branch && region st c x then { r with st := .clean, left := none } else r) := fun x => by rw [← hm]
  have hrec : ∀ {x r}, st.effs x = some r → ∃ r', m.effs x = some r' ∧ r'.shp = r.shp ∧ r'.deps = r.deps ∧ (r.k ≠ .branch → r' = r) ∧ (r'.st = r.st ∨ r'.st = .clean) := by
    intro x r hr; rw [he, hr]
    refine ⟨_, rfl, ?_⟩
    dsimp only [Option.map_some]; split
    · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨rfl, rfl, fun hk => absurd h.1 hk, .inr rfl⟩
    · exact ⟨rfl, rfl, fun _ => rfl, .inl rfl⟩
  have hback : ∀ {x r'}, m.effs x = some r' → ∃ r, st.effs x = some r ∧ r'.shp = r.shp ∧ r'.deps = r.deps ∧ (r.k ≠ .branch → r' = r) ∧ (r'.st = r.st ∨ r'.st = .clean) := by
    intro x r' hr
    cases hx : st.effs x with
    | none => rw [he, hx] at hr; cases hr
    | some r => obtain ⟨q, h1, h2⟩ := hrec hx; rw [hr] at h1; cases h1; exact ⟨r, rfl, h2⟩
  have hs : m.shp = st.shp := by
    funext x; unfold TS.shp
    cases hx : st.effs x with
    | none => rw [he, hx]; rfl
    | some r => obtain ⟨q, h1, h2, _⟩ := hrec hx; rw [h1]; exact congrArg some h2
  have hnc : ∀ x, NC m x → NC st x := by
    rintro x ⟨r', h1, h2⟩
    obtain ⟨r, k1, _, _, _, k5⟩ := hback h1
    exact ⟨r, k1, by rcases k5 with k | k <;> rw [k] at h2 <;> first | exact h2 | exact absurd rfl h2⟩
  have hncb : ∀ x, (∃ s, st.shp x = some s ∧ s.k = .branch) → Below st.shp c x → ¬ NC m x := by
    rintro x ⟨s, h1, h2⟩ h3 ⟨r', h4, h5⟩
    obtain ⟨r, k1, rfl⟩ := shp_inv h1
    rw [he, k1] at h4
    have hreg : region st c x = true := climbs_below i.tree (fun r hk => by simp [hk]) h3 x (Nat.le_refl _)
    have h2 : r.k = .branch := h2
    simp only [h2, hreg, decide_true, Bool.and_self, ↓reduceIte, Option.map_some, Option.some.injEq] at h4
    rw [← h4] at h5; exact h5 rfl
  have hncn : ∀ x, ¬ (∃ s, st.shp x = some s ∧ s.k = .branch) ∨ ¬ Below st.shp c x → NC st x → NC m x := by
    rintro x h1 ⟨r, h2, h3⟩
    rw [NC, he, h2]
    refine ⟨_, rfl, ?_⟩
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exfalso
      rcases h1 with h1 | h1
      · exact h1 ⟨_, shp_some h2, h.1⟩
      · exact h1 (region_below h.2)
    · exact h3
  have r1 : m.sched = st.sched := by rw [← hm]
  have r2 : m.unproc = st.unproc := by rw [← hm]
  have r3 : m.frames = st.frames := by rw [← hm]
  have r4 : m.fresh = st.fresh := by rw [← hm]
  have r5 : m.nfl = st.nfl := by rw [← hm]
  have r6 : m.d = st.d := by rw [← hm]
  have r7 : m.stk = st.stk := by rw [← hm]
  have r8 : m.next = st.next := by rw [← hm]
  have hIU : ∀ x, InU m x ↔ InU st x := fun x => by unfold InU; rw [r2]
  have hnb : ∀ {r : Ef V X}, r.k.br = false → r.k ≠ .branch := fun {r} h hk => by rw [hk] at h; cases h
  have vm : Vl g.x m := by
    refine ⟨by rw [r6]; exact i.vl.dr, fun x r' hr hd hbr hsx => ?_, ⟨fun x r' hr hbr => ?_, by rw [hs, r7, show m.ar = st.ar by rw [← hm]]; exact i.vl.dp.ar⟩, fun x r' hr => ?_⟩
    · obtain ⟨r, k1, k2, _, k4, _⟩ := hback hr
      have hbr' : r.k.br = false := by rw [← show r'.k = r.k from congrArg Shp.k k2]; exact hbr
      have := k4 (hnb hbr'); subst this
      rw [hIU, r6]; exact i.vl.val x r' k1 hd hbr (by unfold stkE at *; rw [← r7]; exact hsx)
    · obtain ⟨r, k1, k2, k3, _⟩ := hback hr
      rw [k3]; exact i.vl.dp.bd x r k1 (by rw [← show r'.k = r.k from congrArg Shp.k k2]; exact hbr)
    · obtain ⟨r, k1, _⟩ := hback hr
      rw [r8]; exact i.vl.lt x r k1
  have cm : Ctx T st m := ⟨.same r3, fun h => by rw [← hm]; exact h, r4, Nat.le_of_eq r5.symm, Nat.le_of_eq r8.symm, fun x s h => ⟨s, by rw [hs]; exact h, rfl, fun _ => rfl⟩,
    fun x _ _ hq r' hr hbr => by
      obtain ⟨r, k1, k2, _, k4, _⟩ := hback hr
      have hbr' : r.k.br = false := by rw [← show r'.k = r.k from congrArg Shp.k k2]; exact hbr
      have := k4 (hnb hbr'); subst this
      rw [hIU]; exact hq r' k1 hbr⟩
  -- the others are scheduled
  have hP : ∀ (s : TS V X R) x, ((s.effs x).any (fun r => !r.k.br && !r.dead && decide (r.status ≠ .clean))) = true → NS s x ∧ NonR s.shp x ∧ ((s.effs x).map (·.status)).getD .clean ≠ .clean := by
    intro s x h
    cases hr : s.effs x with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact ⟨⟨r, hr, h.2⟩, ⟨_, shp_some hr, fun hk => by have hk : r.k = .root := hk; rw [hk] at h; cases h.1.1⟩, h.2⟩
  have u := schedM_up (g := g) (T := T) _ _ hP ((List.range st.next).filter (fun x => decide (x ≠ c) && climbs (fun _ => false) st c x x)) m vm
  have hin := schedM_in (g := g) (T := Non) _ _ hP (fun a b x u hp => by
    cases hr : a.effs x with
    | none => rw [hr] at hp; cases hp
    | some r =>
      rw [hr] at hp
      simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
      obtain ⟨r', k1, _⟩ := u.rec' x r hr
      obtain ⟨q, k2, _, _, _, k6⟩ := u.back k1
      rw [hr] at k2; cases k2
      obtain ⟨q, k3, k4⟩ := u.ns ⟨r, hr, hp.2⟩
      rw [k1] at k3; cases k3
      rw [k1]
      simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨⟨by rw [show r'.k = r.k from congrArg Shp.k k6]; exact hp.1.1, by rw [show r'.dead = r.dead from congrArg Shp.dead k6]; exact hp.1.2⟩, k4⟩)
    ((List.range st.next).filter (fun x => decide (x ≠ c) && climbs (fun _ => false) st c x x)) m vm
  generalize List.foldl _ m _ = b at u hin ⊢
  have hbs : b.shp = st.shp := u.up.sh.shp.trans hs
  have tm : Tree Non m := i.tree.of hs r8 r4 r5 (by rw [← hm]; exact i.tree.act) (by rw [r7]; exact i.tree.sact)
  have bm : Bat m := i.bat.of (by rw [← hm]) r1 r2 (by rw [← hm]) r3 (by rw [← hm]) (ki_eq hs)
  refine ⟨⟨u.up.sh.tree tm, u.up.bat bm, u.vl, fun x hx o hn => ?_⟩, cm.trans u.up.ctx⟩
  rcases u.up.new' (A := Non) hn with h1 | h1
  · rw [hbs] at o
    by_cases hbl : Below st.shp c x
    · -- below the new effect
      by_cases hbr : ∃ s, st.shp x = some s ∧ s.k = .branch
      · exact absurd h1 (hncb x hbr hbl)
      · have hnr : NonR st.shp x := by
          cases hbl with
          | refl => exact hc
          | sub k1 k2 _ _ => exact ⟨_, k1, k2⟩
        have hnbr : ¬ Br st.shp x := by
          rintro ⟨s, k1, k2⟩
          obtain ⟨s', m1, m2⟩ := hnr
          rw [k1] at m1; cases m1
          refine hbr ⟨s, k1, ?_⟩
          revert k2 m2; cases s.k <;> simp [EK.br]
        have hQ : InQ b x := by
          by_cases hxc : x = c
          · subst hxc
            have : InQ st x := hq hnbr (hnc x h1)
            have : InQ m x := by unfold InQ; rw [r1, hIU]; exact this
            exact this.imp (u.up.sq x) (u.up.uq x)
          · refine hin x (List.mem_filter.mpr ⟨List.mem_range.mpr ((i.tree.lt x).mp (by obtain ⟨s, k, _⟩ := hnr; exact ⟨s, k⟩)), ?_⟩) ?_
            · simp only [hxc, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
              exact climbs_below i.tree (fun _ _ => rfl) hbl x (Nat.le_refl _)
            · obtain ⟨r', k1, k2⟩ := h1
              obtain ⟨s, k3, k4⟩ := o.live
              rw [← hs, shp_some k1] at k3; cases k3
              rw [k1]
              simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
              refine ⟨⟨?_, k4⟩, by rw [status_nc k2]; exact k2⟩
              cases hb : r'.k.br with
              | false => rfl
              | true => exact absurd ⟨_, by rw [← hs]; exact shp_some k1, hb⟩ hnbr
        exact due_or_que hQ hn (by rw [hbs]; exact hnr)
    · rcases i.cov x hx o (hnc x h1) with h2 | ⟨h2, h3⟩
      · refine .inl ((h2.lift (b := b) (Q := fun y => Due Non b y ∨ Below st.shp c y) (fun y oy hb' => ?_) (fun p y oy hky _ k1 k2 => ?_) (hbs ▸ o)).resolve_right hbl)
        · by_cases hcy : Below st.shp c y
          · exact .inr hcy
          · refine .inl (.base ?_)
            rcases hb' with k | k | k | k | ⟨k1, k2, k3⟩
            · exact absurd (hA y k) hcy
            · exact .inr (.inl (by unfold Ex; rw [hbs, u.up.sh.fresh, r4, u.up.sh.nfl, r5]; exact k))
            · exact u.up.base (.inr (.inr (.inl (by rw [r3]; exact k))))
            · exact u.up.base (.inr (.inr (.inr (.inl (by rw [r3, hs]; exact k)))))
            · exact u.up.base (.inr (.inr (.inr (.inr ⟨by rw [hs]; exact k1, hncn y (.inr hcy) k2, by unfold InQ; rw [r1, hIU]; exact k3⟩))))
        · obtain ⟨⟨s, m1, m2, m3⟩, _⟩ := id hky
          rcases k2 (oy.kid (hbs ▸ hky)) with k | k
          · by_cases hcp : Below st.shp c p
            · exact .inr (.sub m1 m2 m3 hcp)
            · exact .inl (.down (hbs ▸ hky) k (fun hb => u.up.nc p (hncn p (.inr hcp) (k1 (hbs ▸ hb)))))
          · exact .inr (.sub m1 m2 m3 k)
      · refine .inr ⟨by rw [hbs]; exact h2, u.up.que ?_⟩
        unfold Que InQ at *; rw [r1, hIU, r3]; exact h3
  · exact h1

/-- Step 6 of CreateEffect (sec-createeffect) for an effect that ran when it was created. -/
theorem attachS_inv {T : Nat → Prop} {par : Option Nat} {c n0 : Nat} {rest : List (Nat × Nat)} {st : TS V X R} {s : Shp} (i : Inv g.x Non Non Non st) (hfr : st.fresh = (c, n0) :: rest)
    (hc : st.shp c = some s) (hk : s.k ≠ .root) (hp : s.parent = par) (hf : ∀ q ∈ rest, q.1 ≠ c) (hq : ¬ Br st.shp c → NC st c → InQ st c) :
    Inv g.x Non Non Non (attachS par c n0 st) ∧ Ctx T { st with fresh := rest } (attachS par c n0 st) := by
  have ia : Inv g.x (· = c) (fun x => n0 < st.nfl ∧ Below st.shp c x) Non { st with fresh := rest } := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := i.tree
    refine ⟨⟨t1, t2, t3, t4, fun h1 h2 h3 h4 => ?_, t6, fun q hq => t7 q (by rw [hfr]; exact List.mem_cons_of_mem _ hq), t8, t9⟩, ⟨i.bat.1, i.bat.2, i.bat.3, i.bat.4, i.bat.5, i.bat.6, i.bat.7⟩,
      ⟨i.vl.dr, i.vl.val, ⟨i.vl.dp.1, i.vl.dp.2⟩, i.vl.lt⟩, fun x hx o hn => ?_⟩
    · rcases t5 h1 h2 h3 h4 with k | ⟨q, k1, k2⟩ | k
      · exact .inl k
      · rw [hfr] at k1
        rcases List.mem_cons.mp k1 with k1 | k1
        · subst k1; exact .inr (.inr k2.symm)
        · exact .inr (.inl ⟨q, k1, k2⟩)
      · exact k.elim
    · refine (i.cov x hx o hn).imp (fun h => h.mono (a := st) (b := { st with fresh := rest }) rfl (fun _ _ h => h) (fun y _ hb => .base ?_) o) id
      rcases hb with k | ⟨q, k1, k2, k3⟩ | k
      · exact k.elim
      · rw [hfr] at k1
        rcases List.mem_cons.mp k1 with k1 | k1
        · subst k1; exact .inl ⟨k2, k3⟩
        · exact .inr (.inl ⟨q, k1, k2, k3⟩)
      · exact .inr (.inr k)
  have hpl : ∀ p, par = some p → p < st.next := fun p h => Nat.lt_trans (i.tree.par hc (hp.trans h)) ((i.tree.lt c).mp ⟨s, hc⟩)
  have hn0 : n0 ≤ st.nfl := (i.tree.frs (c, n0) (by rw [hfr]; simp)).1
  have hto : ({ st with fresh := st.fresh.tail } : TS V X R) = { st with fresh := rest } := by rw [hfr]; rfl
  unfold attachS; rw [hto]
  obtain ⟨i2, c2, sp⟩ := attach_inv (T := T) (E' := Non) ia hc (fun _ => hp) hpl hf (fun _ h => .inl h)
  generalize attach par c { st with fresh := rest } = a at i2 c2 sp ⊢
  dsimp only
  have hnfl : a.nfl = st.nfl := sp.nfl
  split
  · obtain ⟨s', m1, m2, m3⟩ := c2.ki c s hc
    obtain ⟨i3, c3⟩ := resched_inv (T := T) (c := c) i2 (fun x h => sp.below h.2) ⟨s', m1, by rw [m2]; exact hk⟩ (fun h1 h2 => by
      have := hq (fun h => h1 (sp.br.mpr h)) (sp.nc.mp h2)
      unfold InQ InU at *; rw [sp.sched, sp.unproc]; exact this)
    exact ⟨i3, c2.trans c3⟩
  · rename_i hcond
    refine ⟨i2.weak (fun _ _ _ _ _ => id) (fun x o ⟨h1, h2⟩ => ?_) (fun _ _ _ => id), c2⟩
    have oc := Open.low (sp.below h2) o
    obtain ⟨s', m1, m2⟩ := oc.live
    obtain ⟨r, m3, rfl⟩ := shp_inv m1
    apply hcond
    rw [hnfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, liveB_iff.mpr ⟨r, m3, m2⟩⟩

/-! ### Pauses -/

/-- Steps 1 and 2 of PauseEffect (sec-pauseeffect). -/
theorem pause_inv {E A H T : Nat → Prop} (e : Nat) {st : TS V X R} (i : Inv g.x E A H st) : Inv g.x E A H (pauseE e st) ∧ Ctx T st (pauseE e st) := by
  unfold pauseE; split
  · exact ⟨i, .refl _ _⟩
  · refine (fun k => ⟨(UpV.of' k.1.vl (emit_up (.pause e) _ T) rfl ⟨rfl, rfl⟩).inv k.1, k.2.trans (emit_up (.pause e) _ T).ctx⟩ :
      ∀ {b}, Inv g.x E A H b ∧ Ctx T st b → Inv g.x E A H (emit (.pause e) b) ∧ Ctx T st (emit (.pause e) b)) ?_
    generalize hb : ({ st with effs := fun x => (st.effs x).map (fun r => if region st e x then { r with inert := true, own := r.own || decide (x = e) } else r) } : TS V X R) = b
    have he : ∀ x, b.effs x = (st.effs x).map (fun r => if region st e x then { r with inert := true, own := r.own || decide (x = e) } else r) := fun x => by rw [← hb]
    have hrec : ∀ {x r}, st.effs x = some r → ∃ r', b.effs x = some r' ∧ r'.k = r.k ∧ r'.parent = r.parent ∧ r'.kids = r.kids ∧ r'.dead = r.dead ∧ (r'.st = r.st ∧ r'.left = r.left) ∧
        r'.deps = r.deps ∧ r'.ran = r.ran ∧ (r.inert = true → r'.inert = true) ∧ ((r.own = true → r.inert = true) → r'.own = true → r'.inert = true) := by
      intro x r hr; rw [he, hr]; refine ⟨_, rfl, ?_⟩
      dsimp only; split
      · exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, id, id⟩
    have hnone : ∀ {x}, st.effs x = none → b.effs x = none := fun {x} h => by rw [he, h]; rfl
    have sp : Sp st b := by
      refine ⟨fun x r hr => ?_, fun x => hnone, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨r', h1, h2, h3, _, h5, h6, h7, h8, h9, h10⟩ := hrec hr
        exact ⟨r', h1, h2, fun _ => h3, h9, h10, fun h => h5.trans h, h6, h7, h8, fun p h => h3.symm.trans h⟩
      all_goals rw [← hb]
    refine ⟨sp.inv i (fun p q' hq => ?_) (fun p x s hk _ _ => .inl ?_) (fun _ => id) (fun _ => id), sp.ctx⟩
    · obtain ⟨r', h1, rfl⟩ := shp_inv hq
      cases hr : st.effs p with
      | none => rw [hnone hr] at h1; cases h1
      | some r =>
        obtain ⟨r2, h2, _, _, h5, _⟩ := hrec hr
        rw [h1] at h2; cases h2
        exact ⟨_, shp_some hr, fun x hx => by have hx : x ∈ r'.kids := hx; rw [h5] at hx; exact hx⟩
    · obtain ⟨⟨s0, h1, h2, h3⟩, q, h4, h5⟩ := hk
      obtain ⟨r, k1, rfl⟩ := shp_inv h1
      obtain ⟨p', k2, rfl⟩ := shp_inv h4
      obtain ⟨r', m1, m2, m3, _⟩ := hrec k1
      obtain ⟨p2, n1, _, _, n4, _⟩ := hrec k2
      exact ⟨⟨_, shp_some m1, fun hk => h2 (m2.symm.trans hk), m3.trans h3⟩, _, shp_some n1, by show x ∈ p2.kids; rw [n4]; exact h5⟩

/-- ResumeEffect (sec-resumeeffect): every effect that is open afterwards was open before, or it is scheduled if it has a
  mark. -/
theorem resume_inv {T : Nat → Prop} (e : Nat) {st : TS V X R} (i : Inv g.x Non Non Non st) : Inv g.x Non Non Non (resumeE e st) ∧ Ctx T st (resumeE e st) := by
  unfold resumeE; split
  · exact ⟨i, .refl _ _⟩
  · rename_i hroot
    dsimp only
    obtain ⟨inR, hinR⟩ : ∃ inR : Nat → Bool, ∀ x, inR x = climbs (fun r => decide (r.k = .root) || r.own) st e x x := ⟨_, fun _ => rfl⟩
    simp only [← hinR]
    generalize hm : ({ st with effs := fun x => (st.effs x).map (fun r => if inR x then { r with inert := false, own := r.own && decide (x ≠ e) } else r) } : TS V X R) = m
    have he : ∀ x, m.effs x = (st.effs x).map (fun r => if inR x then { r with inert := false, own := r.own && decide (x ≠ e) } else r) := fun x => by rw [← hm]
    have hrec : ∀ {x r}, st.effs x = some r → ∃ r', m.effs x = some r' ∧ r'.k = r.k ∧ r'.parent = r.parent ∧ r'.kids = r.kids ∧ r'.dead = r.dead ∧ (r'.st = r.st ∧ r'.left = r.left) ∧
        r'.deps = r.deps ∧ r'.ran = r.ran ∧ (inR x = false → r' = r) ∧ (inR x = true → r'.own = (r.own && decide (x ≠ e))) := by
      intro x r hr; rw [he, hr]; refine ⟨_, rfl, ?_⟩
      dsimp only; split
      · rename_i h; exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, fun h' => (by rw [h] at h'; cases h'), fun _ => rfl⟩
      · rename_i h; exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, fun _ => rfl, fun h' => absurd h' h⟩
    have hback : ∀ {x r'}, m.effs x = some r' → ∃ r, st.effs x = some r ∧ r'.k = r.k ∧ r'.parent = r.parent ∧ r'.kids = r.kids ∧ r'.dead = r.dead ∧ (r'.st = r.st ∧ r'.left = r.left) ∧
        r'.deps = r.deps ∧ r'.ran = r.ran ∧ (inR x = false → r' = r) ∧ (inR x = true → r'.own = (r.own && decide (x ≠ e))) := by
      intro x r' hr
      cases hx : st.effs x with
      | none => rw [he, hx] at hr; cases hr
      | some r => obtain ⟨q, h1, h2⟩ := hrec hx; rw [hr] at h1; cases h1; exact ⟨r, rfl, h2⟩
    have hsb : ∀ {x s'}, m.shp x = some s' → ∃ s, st.shp x = some s ∧ s'.k = s.k ∧ s'.parent = s.parent ∧ s'.kids = s.kids ∧ s'.dead = s.dead := by
      intro x s' h
      obtain ⟨r', h1, rfl⟩ := shp_inv h
      obtain ⟨r, k1, k2, k3, k4, k5, _⟩ := hback h1
      exact ⟨_, shp_some k1, k2, k3, k4, k5⟩
    have hsf : ∀ {x s}, st.shp x = some s → ∃ s', m.shp x = some s' ∧ s'.k = s.k ∧ s'.parent = s.parent ∧ s'.kids = s.kids ∧ s'.dead = s.dead := by
      intro x s h
      obtain ⟨r, h1, rfl⟩ := shp_inv h
      obtain ⟨r', k1, k2, k3, k4, k5, _⟩ := hrec h1
      exact ⟨_, shp_some k1, k2, k3, k4, k5⟩
    have hkid : ∀ {p x}, Kid st.shp p x → Kid m.shp p x := by
      rintro p x ⟨⟨s, h1, h2, h3⟩, q, h4, h5⟩
      obtain ⟨s', k1, k2, k3, _⟩ := hsf h1
      obtain ⟨q', m1, _, _, m4, _⟩ := hsf h4
      exact ⟨⟨s', k1, by rw [k2]; exact h2, k3.trans h3⟩, q', m1, by rw [m4]; exact h5⟩
    have hbr : ∀ {x}, Br m.shp x ↔ Br st.shp x := by
      intro x; constructor
      · rintro ⟨s, h1, h2⟩; obtain ⟨s', k1, k2, _⟩ := hsb h1; exact ⟨s', k1, by rw [← k2]; exact h2⟩
      · rintro ⟨s, h1, h2⟩; obtain ⟨s', k1, k2, _⟩ := hsf h1; exact ⟨s', k1, by rw [k2]; exact h2⟩
    have hbel : ∀ {c x}, Below st.shp c x → Below m.shp c x := by
      intro c x h; induction h with
      | refl => exact .refl
      | sub h1 h2 h3 _ ih => obtain ⟨s', k1, k2, k3, _⟩ := hsf h1; exact .sub k1 (by rw [k2]; exact h2) (k3.trans h3) ih
    have hnc : ∀ x, NC m x ↔ NC st x := by
      intro x; constructor
      · rintro ⟨r', h1, h2⟩; obtain ⟨r, k1, _, _, _, _, k6, _⟩ := hback h1; exact ⟨r, k1, by rw [← k6.1]; exact h2⟩
      · rintro ⟨r, h1, h2⟩; obtain ⟨r', k1, _, _, _, _, k6, _⟩ := hrec h1; exact ⟨r', k1, by rw [k6.1]; exact h2⟩
    have hopen : ∀ {x}, Open m.shp x → Open st.shp x ∨ inR x = true := by
      intro x o; induction o with
      | root h1 h2 h3 => obtain ⟨s, k1, k2, _, _, k5⟩ := hsb h1; exact .inl (.root k1 (k5 ▸ h2) (k2 ▸ h3))
      | @sub x p s' h1 h2 h3 h4 h5 _ ih =>
        cases hx : inR x with
        | true => exact .inr rfl
        | false =>
          refine .inl ?_
          obtain ⟨r', k1, rfl⟩ := shp_inv h1
          obtain ⟨r, k2, _, _, _, _, _, _, _, k9, _⟩ := hback k1
          have := k9 hx; subst this
          have h1' : st.shp x = some r'.shp := shp_some k2
          rcases ih with ih | ih
          · exact .sub h1' h2 h3 h4 h5 ih
          · exfalso
            have hpx := i.tree.par h1' h5
            have hown : r'.own = false := by
              cases ho : r'.own with
              | false => rfl
              | true => have := i.tree.own h1' ho; rw [h4] at this; cases this
            rw [hinR] at hx ih
            cases x with
            | zero => omega
            | succ k =>
              have : climbs (fun r => decide (r.k = .root) || r.own) st e (k + 1) (k + 1) = true := by
                unfold climbs; rw [k2]; dsimp only
                rw [show r'.parent = some p from h5, hown, decide_eq_false (show ¬ r'.k = .root from h3)]
                simp [climbs_mono (show p ≤ k by omega) ih]
              rw [this] at hx; cases hx
    have r1 : m.sched = st.sched := by rw [← hm]
    have r2 : m.unproc = st.unproc := by rw [← hm]
    have r3 : m.frames = st.frames := by rw [← hm]
    have r4 : m.fresh = st.fresh := by rw [← hm]
    have r5 : m.nfl = st.nfl := by rw [← hm]
    have r6 : m.d = st.d := by rw [← hm]
    have r7 : m.stk = st.stk := by rw [← hm]
    have r8 : m.next = st.next := by rw [← hm]
    have hIU : ∀ x, InU m x ↔ InU st x := fun x => by unfold InU; rw [r2]
    have vm : Vl g.x m := by
      refine ⟨by rw [r6]; exact i.vl.dr, fun x r' hr hd hb hsx => ?_, ⟨fun x r' hr hb => ?_, ?_⟩, fun x r' hr => ?_⟩
      · obtain ⟨r, k1, k2, _, _, k5, k6, k7, k8, _⟩ := hback hr
        unfold Seen Ef.status; rw [hIU, r6, k2, k6.1, k6.2, k7, k8]; exact i.vl.val x r k1 (k5 ▸ hd) (k2 ▸ hb) (by unfold stkE at *; rw [← r7]; exact hsx)
      · obtain ⟨r, k1, k2, _, _, _, _, k7, _⟩ := hback hr
        rw [k7]; exact i.vl.dp.bd x r k1 (k2 ▸ hb)
      · rw [r7, show m.ar = st.ar by rw [← hm]]; exact arOk_br (fun x => hbr.mp) i.vl.dp.ar
      · obtain ⟨r, k1, _⟩ := hback hr; rw [r8]; exact i.vl.lt x r k1
    have tm : Tree Non m := by
      obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := i.tree
      refine ⟨fun x => ?_, fun {x s p} h1 h2 => ?_, fun {x s} h1 h2 => ?_, fun {p q x} h1 h2 => ?_, fun {x s p} h1 h2 h3 h4 => ?_, fun {x s} h1 h2 => ?_, fun q hq => ?_, ?_, ?_⟩
      · rw [r8, ← t1]; exact ⟨fun ⟨_, h⟩ => let ⟨s, h, _⟩ := hsb h; ⟨s, h⟩, fun ⟨_, h⟩ => let ⟨s, h, _⟩ := hsf h; ⟨s, h⟩⟩
      · obtain ⟨s0, k1, _, k3, _⟩ := hsb h1; exact t2 k1 (k3 ▸ h2)
      · obtain ⟨s0, k1, k2, k3, _⟩ := hsb h1; rw [k3]; exact t3 k1 (k2 ▸ h2)
      · obtain ⟨s0, k1, _, _, k4, _⟩ := hsb h1
        obtain ⟨s2, m1, m2⟩ := t4 k1 (k4 ▸ h2)
        obtain ⟨s3, n1, n2, n3, _⟩ := hsf m1
        exact ⟨s3, n1, fun hk => n3.trans (m2 (n2 ▸ hk))⟩
      · obtain ⟨s0, k1, k2, k3, _, k5⟩ := hsb h1
        refine (t5 k1 (k5 ▸ h2) (k2 ▸ h3) (k3 ▸ h4)).imp hkid (Or.imp (by rw [r4]; exact id) id)
      · obtain ⟨r', k1, rfl⟩ := shp_inv h1
        obtain ⟨r, k2, _, _, _, _, _, _, _, k9, k10⟩ := hback k1
        cases hx : inR x with
        | false => have := k9 hx; subst this; exact t6 (shp_some k2) h2
        | true =>
          exfalso
          have h2 : r'.own = true := h2
          rw [k10 hx] at h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          rw [hinR] at hx
          cases x with
          | zero => unfold climbs at hx; simp at hx; exact h2.2 hx
          | succ k => unfold climbs at hx; rw [k2] at hx; simp [h2.1] at hx; exact h2.2 hx
      · rw [r4] at hq; rw [r5]
        obtain ⟨m1, ⟨s0, m2, m3⟩, m4⟩ := t7 q hq
        obtain ⟨s3, n1, n2, _⟩ := hsf m2
        refine ⟨m1, ⟨s3, n1, by rw [n2]; exact m3⟩, fun p s' h => ?_⟩
        obtain ⟨s4, k1, _, _, k4, _⟩ := hsb h
        rw [k4]; exact m4 p s4 k1
      · rw [r8, show m.act = st.act by rw [← hm]]; exact t8
      · rw [r7, r8]; exact t9
    have bm : Bat m := i.bat.of (by rw [← hm]) r1 r2 (by rw [← hm]) r3 (by rw [← hm]) (fun x s h => let ⟨s', h1, h2, _⟩ := hsf h; ⟨s', h1, h2⟩)
    have cm : Ctx T st m := ⟨.same r3, fun h => by rw [← hm]; exact h, r4, Nat.le_of_eq r5.symm, Nat.le_of_eq r8.symm, fun x s h => let ⟨s', h1, h2, h3, _⟩ := hsf h; ⟨s', h1, h2, fun _ => h3⟩,
      fun x _ _ hq r' hr hb => by
        obtain ⟨r, k1, k2, _, _, _, k6, k7, _⟩ := hback hr
        unfold Ef.status; rw [hIU, k2, k6.1, k6.2, k7]; exact hq r k1 (k2 ▸ hb)⟩
    have hnr : ∀ x, inR x = true → (∃ s, m.shp x = some s) → NonR m.shp x := by
      rintro x hx ⟨s, hs⟩
      refine ⟨s, hs, fun hk => ?_⟩
      obtain ⟨s0, k1, k2, _⟩ := hsb hs
      obtain ⟨r, k3, rfl⟩ := shp_inv k1
      have hk' : r.k = .root := k2.symm.trans hk
      rw [hinR] at hx
      have hxe : x = e := by
        cases x with
        | zero => unfold climbs at hx; simpa using hx
        | succ k => unfold climbs at hx; rw [k3] at hx; simpa [hk'] using hx
      subst hxe; rw [k3] at hroot; simp [hk'] at hroot
    have hfold : ((List.range st.next).filter inR).foldl (fun s x => if s.nc x then scheduleE x .maybe s else s) m =
        ((List.range st.next).filter inR).foldl (fun s x => if (fun (s : TS V X R) x => s.nc x && decide ((s.shp x).map (·.k) ≠ some .root)) s x then scheduleE x ((fun _ _ => St.maybe) s x) s else s) m := by
      have key : ∀ (l : List Nat) (a : TS V X R), a.shp = m.shp → (∀ x ∈ l, inR x = true) →
          l.foldl (fun s x => if s.nc x then scheduleE x .maybe s else s) a =
          l.foldl (fun s x => if (fun (s : TS V X R) x => s.nc x && decide ((s.shp x).map (·.k) ≠ some .root)) s x then scheduleE x ((fun _ _ => St.maybe) s x) s else s) a := by
        intro l; induction l with
        | nil => intro a _ _; rfl
        | cons x l ih =>
          intro a ha hl
          rw [List.foldl_cons, List.foldl_cons]
          have hcond : (a.nc x && decide ((a.shp x).map (·.k) ≠ some .root)) = a.nc x := by
            cases hnx : a.nc x with
            | false => rfl
            | true =>
              have hex : ∃ s, m.shp x = some s := by
                rw [← ha, shp_ex]; unfold TS.nc at hnx
                cases h : a.effs x with
                | none => rw [h] at hnx; cases hnx
                | some r => exact ⟨r, rfl⟩
              obtain ⟨s, k1, k2⟩ := hnr x (hl x (by simp)) hex
              rw [ha, k1]; simp [k2]
          dsimp only
          by_cases hnx : a.nc x = true
          · rw [ite_eq_left hnx, ite_eq_left (hcond.trans hnx)]
            refine ih _ ?_ (fun y hy => hl y (by simp [hy]))
            rw [← ha]; exact scheduleE_shp ..
          · rw [ite_eq_right hnx, ite_eq_right (fun h => hnx (hcond.symm.trans h))]
            exact ih _ ha (fun y hy => hl y (by simp [hy]))
      exact key _ m rfl (fun x hx => (List.mem_filter.mp hx).2)
    rw [hfold]
    have hP : ∀ (s : TS V X R) x, (s.nc x && decide ((s.shp x).map (·.k) ≠ some .root)) = true → NS s x ∧ NonR s.shp x ∧ St.maybe ≠ .clean := by
      intro s x h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      cases hr : s.effs x with
      | none => unfold TS.nc at h; rw [hr] at h; cases h.1
      | some r =>
        unfold TS.nc at h; rw [hr, shp_some hr] at h
        exact ⟨⟨r, hr, by simpa using h.1⟩, ⟨_, shp_some hr, fun hk => h.2 (congrArg some hk)⟩, by simp⟩
    have ncB : ∀ (s : TS V X R) x, NS s x → s.nc x = true := by
      rintro s x ⟨r, h1, h2⟩; unfold TS.nc; rw [h1]; simpa using h2
    have u := schedM_up (g := g) (T := T) _ _ hP ((List.range st.next).filter inR) m vm
    have hin' := schedM_in (g := g) (T := Non) _ _ hP (fun a b x u hp => by
      have h1 := (hP a x hp).1
      rw [ncB b x (u.ns h1), u.sh.shp]
      rw [ncB a x h1] at hp; exact hp) ((List.range st.next).filter inR) m vm
    generalize List.foldl _ m _ = b at u hin' ⊢
    refine ⟨⟨u.up.sh.tree tm, u.up.bat bm, u.vl, fun x hx o hn => ?_⟩, cm.trans u.up.ctx⟩
    rcases u.up.new' (A := Non) hn with h1 | h1
    · have o' := o; rw [u.up.sh.shp] at o'
      have sched : inR x = true → Due Non b x ∨ (¬ Br b.shp x ∧ Que b x) := by
        intro hx'
        obtain ⟨s, hs, _⟩ := o'.live
        have hnrx := hnr x hx' ⟨s, hs⟩
        refine due_or_que (hin' x (List.mem_filter.mpr ⟨List.mem_range.mpr ?_, hx'⟩) ?_) hn (by rw [u.up.sh.shp]; exact hnrx)
        · obtain ⟨s0, hs0, _⟩ := hsb hs; exact (i.tree.lt x).mp ⟨s0, hs0⟩
        · obtain ⟨s', k1, k2⟩ := hnrx
          rw [ncB m x h1.ns, k1]; simp [k2]
      rcases hopen o' with ho | ho
      · rcases i.cov x hx ho ((hnc x).mp h1) with h2 | ⟨h2, h3⟩
        · refine .inl (h2.lift (b := b) (Q := Due Non b) (fun y oy hb' => ?_) (fun p y oy hky _ k1 k2 => ?_) o)
          · refine .base (u.up.base ?_)
            rcases hb' with k | ⟨q, k1, k2, k3⟩ | k | ⟨f, k1, q, k2, k3, k4⟩ | ⟨⟨s, k1, k0⟩, k2, k3⟩
            · exact .inl k
            · exact .inr (.inl ⟨q, by rw [r4]; exact k1, by rw [r5]; exact k2, hbel k3⟩)
            · exact .inr (.inr (.inl (by rw [r3]; exact k)))
            · exact .inr (.inr (.inr (.inl ⟨f, by rw [r3]; exact k1, q, k2, hkid k3, k4⟩)))
            · obtain ⟨s', m1, m2, _⟩ := hsf k1
              exact .inr (.inr (.inr (.inr ⟨⟨s', m1, m2.trans k0⟩, (hnc y).mpr k2, by unfold InQ; rw [r1, hIU]; exact k3⟩)))
          · have hky' : Kid b.shp p y := by rw [u.up.sh.shp]; exact hkid hky
            exact .down hky' (k2 (oy.kid hky')) (fun h => u.up.nc p ((hnc p).mpr (k1 (hbr.mp (by rw [← u.up.sh.shp]; exact h)))))
        · refine .inr ⟨fun h => h2 (hbr.mp (by rw [← u.up.sh.shp]; exact h)), u.up.que ?_⟩
          unfold Que InQ at *; rw [r1, hIU, r3]; exact h3
      · exact sched ho
    · exact h1

end

end SvelteReactivity.Pkg07Reactivity13
