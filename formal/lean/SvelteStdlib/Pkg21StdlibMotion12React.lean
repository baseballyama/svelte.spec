/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: the last run of an effect of the machine of package 07-reactivity-09, and what makes it
  run again (sec-markreactions, sec-flushbatch).

  `last_run`: in every state that a program reaches, what an effect has done last is one complete run of its function, from a state in
  which it was not running. `changed_reruns`: whatever code changes the value of a source that the last run has read, a run of the effect has
  started when a flush completes. The theorems about `Spring`, `Tween`, templates and `of` follow from them.
  Clause references: those of `Pkg21StdlibMotion12.lean`, sec-set, sec-markreactions, sec-updatereaction, sec-flushbatch, sec-destroyeffect.
-/
import SvelteStdlib.Pkg21StdlibMotion12Unsafe

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09

abbrev MTask := SvelteReactivity.Pkg07Reactivity09.Task MV

/-! ### What one change leaves of an effect that is not running -/

/-- The effect `c` is as it was, except for its [[Status]] and its children; it may have been destroyed. (sec-reactivity-effect-records) -/
structure Same (c : Nat) (a b : St MV) : Prop where
  ne : a.ne ≤ b.ne
  kind : (b.effs c).kind = (a.effs c).kind
  fn : (b.effs c).fn = (a.effs c).fn
  parent : (b.effs c).parent = (a.effs c).parent
  deps : (b.effs c).deps = (a.effs c).deps
  begun : (b.effs c).begun = (a.effs c).begun
  lost : (b.effs c).lost = (a.effs c).lost
  dead : (a.effs c).dead = true → (b.effs c).dead = true
  run : b.runningRx (.eff c) = true → a.runningRx (.eff c) = true

theorem Same.of_eq {c : Nat} {a b : St MV} (h1 : a.ne ≤ b.ne) (h2 : b.effs c = a.effs c)
    (h3 : b.runningRx (.eff c) = true → a.runningRx (.eff c) = true) : Same c a b :=
  ⟨h1, by rw [h2], by rw [h2], by rw [h2], by rw [h2], by rw [h2], by rw [h2], fun h => by rw [h2]; exact h, h3⟩

theorem Same.trans {c : Nat} {a b d : St MV} (h1 : Same c a b) (h2 : Same c b d) : Same c a d :=
  ⟨Nat.le_trans h1.ne h2.ne, h2.kind.trans h1.kind, h2.fn.trans h1.fn, h2.parent.trans h1.parent, h2.deps.trans h1.deps, h2.begun.trans h1.begun,
    h2.lost.trans h1.lost, fun h => h2.dead (h1.dead h), fun h => h1.run (h2.run h)⟩

theorem same_set {c x : Nat} {a b : St MV} {r : ER MV} (hn : b.ne = a.ne) (he : b.effs = fset a.effs x r)
    (h : r.kind = (a.effs x).kind ∧ r.fn = (a.effs x).fn ∧ r.parent = (a.effs x).parent ∧ r.deps = (a.effs x).deps ∧ r.begun = (a.effs x).begun ∧
      r.lost = (a.effs x).lost ∧ r.dead = (a.effs x).dead)
    (hr : b.runningRx (.eff c) = true → a.runningRx (.eff c) = true) : Same c a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have K : ∀ {β : Type} (g : ER MV → β), g r = g (a.effs x) → g (b.effs c) = g (a.effs c) := by
    intro β g hg; rw [he]; exact fset_same_fields g a.effs x r hg c
  exact ⟨Nat.le_of_eq hn.symm, K (·.kind) h1, K (·.fn) h2, K (·.parent) h3, K (·.deps) h4, K (·.begun) h5, K (·.lost) h6,
    fun h => (K (·.dead) h7).trans h, hr⟩

/-- A change leaves an effect that is not running as it was, unless it is the start of a run of the effect. -/
theorem step_same {fl : Bool} {c : Nat} {a b : St MV} (m : Step cfg fl a b) (hc : c ≠ a.ne ∨ b.ne = a.ne) (hrun : a.runningRx (.eff c) = false) :
    Same c a b ∨ ∃ r, b.log = a.log ++ [.start r (.eff c)] := by
  have L := Nat.le_refl
  have S : ∀ {F : Run} {rest : List Run}, a.runs = F :: rest → F.rx ≠ .eff c := by
    intro F rest hr he
    rw [running_iff.mpr ⟨F, by rw [hr]; exact List.mem_cons_self, he⟩] at hrun; cases hrun
  cases m with
  | say | prune | takeUsers => exact .inl (.of_eq (L _) rfl id)
  | newSrc v =>
    refine .inl (.of_eq ?_ ?_ (fun h => shape_running (show Shape a (newSrc v a) from ownS_shape _ _) _ ▸ h))
    · simp only [newSrc, (ownS_fields _ _).2.2.2.1]; exact L _
    · simp only [newSrc, (ownS_fields _ _).2.2.1]
  | newDer fn =>
    refine .inl (.of_eq ?_ ?_ (fun h => shape_running (show Shape a (newDer fn a) from ownS_shape _ _) _ ▸ h))
    · simp only [newDer, (ownS_fields _ _).2.2.2.1]; exact L _
    · simp only [newDer, (ownS_fields _ _).2.2.1]
  | newEff kind fn => exact .inl (.of_eq (Nat.le_succ _) (by simp [newEff, fset_ne _ _ (hc.resolve_right (fun h => absurd h (Nat.succ_ne_self _)))]) id)
  | attach e =>
    unfold attach; split
    · exact .inl (same_set rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ id)
    · exact .inl (.of_eq (L _) rfl id)
  | record u s hs =>
    have hx := shape_running (record_shape u s a) (.eff c)
    exact .inl (.of_eq (by rw [(record_mem u s a).ne]; exact L _) (by rw [(record_mem u s a).effs]) (fun h => hx ▸ h))
  | wr j v hj =>
    have hx := shape_running (wr_shape j v a) (.eff c)
    have M : ∀ {β : Type} (g : ER MV → β), (∀ r : ER MV, ∀ s, g { r with status := s } = g r) → g ((wr j v a).effs c) = g (a.effs c) := by
      intro β g hg; unfold wr; rw [(noteWrite_rest j _).1, mark_effs]; split
      · exact hg _ _
      · rfl
    exact .inl ⟨by unfold wr; rw [(noteWrite_rest j _).2.2.2.2.2.2.1]; exact L _, M (·.kind) (fun _ _ => rfl), M (·.fn) (fun _ _ => rfl),
      M (·.parent) (fun _ _ => rfl), M (·.deps) (fun _ _ => rfl), M (·.begun) (fun _ _ => rfl), M (·.lost) (fun _ _ => rfl),
      fun h => (M (·.dead) (fun _ _ => rfl)).trans h, fun h => hx ▸ h⟩
  | beginD d =>
    have : (beginD d a).runningRx (.eff c) = a.runningRx (.eff c) := by simp [St.runningRx, beginD, St.emit]
    exact .inl (.of_eq (L _) rfl (fun h => this ▸ h))
  | beginE e =>
    by_cases he : e = c
    · subst he; exact .inr ⟨_, rfl⟩
    · have hr : (beginE e a).effs c = a.effs c := by simp [beginE, St.emit, fset_ne _ _ (Ne.symm he)]
      have : (beginE e a).runningRx (.eff c) = a.runningRx (.eff c) := by simp [St.runningRx, beginE, St.emit, he]
      exact .inl (.of_eq (L _) hr (fun h => this ▸ h))
  | endD v =>
    unfold endD; split
    · rename_i hr
      refine .inl (.of_eq (L _) rfl (running_tail hr ?_))
      split
      · exact pass_vcore _ _
      · rfl
    · exact .inl (.of_eq (L _) rfl id)
  | endE =>
    unfold endE; split
    · rename_i F rest hr
      split
      · rename_i e hrx
        have he : c ≠ e := fun hh => S hr (hh ▸ hrx)
        exact .inl (.of_eq (L _) (by dsimp only; rw [fset_ne _ _ he]) (running_tail hr (pass_vcore _ _)))
      · exact .inl (.of_eq (L _) rfl id)
    · exact .inl (.of_eq (L _) rfl id)
  | endErr =>
    unfold endErr; split
    · rename_i F rest hr
      split
      · rename_i e hrx
        have he : c ≠ e := fun hh => S hr (hh ▸ hrx)
        exact .inl (.of_eq (L _) (by simp only [St.emit]; rw [fset_ne _ _ he]) (running_tail hr rfl))
      · exact .inl (.of_eq (L _) rfl id)
    · exact .inl (.of_eq (L _) rfl id)
  | kill self e =>
    refine .inl ⟨L _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, id⟩ <;> (simp only [kill]; split <;> first | rfl | exact id | exact fun _ => rfl)
  | drop e => unfold drop; split <;> exact .inl (.of_eq (L _) rfl id)
  | settle e =>
    have h' : Same c a (a.setE e { a.effs e with status := .clean }) := same_set rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ id
    unfold settle; split
    · refine .inl (h'.trans ?_)
      unfold drop; split <;> exact .of_eq (L _) rfl id
    · exact .inl (.of_eq (L _) rfl id)

theorem drop_rest (e : Nat) (a : St MV) : (drop e a).ne = a.ne ∧ (drop e a).ns = a.ns ∧ (drop e a).wv = a.wv ∧ (drop e a).sver = a.sver ∧
    (drop e a).sval = a.sval ∧ (drop e a).log = a.log := by
  unfold drop; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem settle_rest (e : Nat) (a : St MV) : (settle e a).ne = a.ne ∧ (settle e a).ns = a.ns ∧ (settle e a).wv = a.wv ∧ (settle e a).sver = a.sver ∧
    (settle e a).sval = a.sval ∧ (settle e a).log = a.log := by
  unfold settle; split
  · exact drop_rest e (a.setE e { a.effs e with status := .clean })
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only the creation of an effect changes the number of effects. -/
theorem step_new {fl : Bool} {c : Nat} {a b : St MV} (m : Step cfg fl a b) (hc : a.ne ≤ c) (hb : c < b.ne) : (b.effs c).begun = false := by
  have R : b.ne ≤ a.ne → (b.effs c).begun = false := fun h => absurd hb (by omega)
  cases m with
  | newEff kind fn =>
    have : c = a.ne := by simp only [newEff] at hb; omega
    subst this; simp [newEff]
  | newSrc v => exact R (by simp only [newSrc, (ownS_fields _ _).2.2.2.1]; exact Nat.le_refl _)
  | newDer v => exact R (by simp only [newDer, (ownS_fields _ _).2.2.2.1]; exact Nat.le_refl _)
  | record u s h => exact R (Nat.le_of_eq (record_mem u s a).ne)
  | wr j v h => exact R (by unfold wr; rw [(noteWrite_rest j _).2.2.2.2.2.2.1]; exact Nat.le_refl _)
  | settle e => exact R (Nat.le_of_eq (settle_rest e a).1)
  | _ =>
    refine R (Nat.le_of_eq ?_)
    simp only [St.emit, attach, beginD, beginE, endD, endE, endErr, kill, drop, prune, takeUsers, St.setE] <;> (repeat' split) <;> rfl

/-- A change records at most one event. -/
theorem step_one {fl : Bool} {a b : St MV} (m : Step cfg fl a b) : ∃ l, b.log = a.log ++ l ∧ l.length ≤ 1 := by
  have R : ∀ {l : List (Ev MV)}, l = a.log → ∃ l', l = a.log ++ l' ∧ l'.length ≤ 1 := fun h => ⟨[], by simp [h], by simp⟩
  have R1 : ∀ e : Ev MV, ∃ l', a.log ++ [e] = a.log ++ l' ∧ l'.length ≤ 1 := fun e => ⟨[e], rfl, by simp⟩
  cases m with
  | say v => exact R1 _
  | beginD d => exact R1 _
  | beginE e => exact R1 _
  | newEff | kill | prune | takeUsers => exact R rfl
  | newSrc v => unfold newSrc ownS; split <;> first | exact R1 _ | exact R rfl
  | newDer fn => unfold newDer ownS; split <;> first | exact R1 _ | exact R rfl
  | attach e => unfold attach; split <;> exact R rfl
  | record => unfold record; split <;> first | exact R1 _ | exact R rfl
  | wr i v => unfold wr; rw [(noteWrite_rest i _).2.2.1]; exact R1 _
  | endD => unfold endD; split <;> exact R rfl
  | endE => unfold endE; repeat' split
            all_goals exact R rfl
  | endErr => unfold endErr; repeat' split
              all_goals first | exact R rfl | exact R1 _
  | drop e => unfold drop; split <;> exact R rfl
  | settle e => unfold settle drop; repeat' split
                all_goals exact R rfl

/-! ### Values and versions -/

/-- A change gives a source a new version, or leaves its value. (sec-internalset step 5) -/
theorem step_val {fl : Bool} {i : Nat} {a b : St MV} (m : Step cfg fl a b) (hi : i < a.ns) :
    (b.sver i = a.sver i ∧ b.sval i = a.sval i) ∨ (b.sver i = a.wv + 1) := by
  have K : ∀ {x : St MV}, x.sver = a.sver → x.sval = a.sval → (x.sver i = a.sver i ∧ x.sval i = a.sval i) ∨ (x.sver i = a.wv + 1) :=
    fun h1 h2 => .inl ⟨by rw [h1], by rw [h2]⟩
  cases m with
  | wr j v hj =>
    obtain ⟨_, _, _, _, _, _, _, e8, _⟩ := noteWrite_rest j (mark j (put j v a))
    have h1 : (wr j v a).sver i = if i = j then a.wv + 1 else a.sver i := by unfold wr; rw [e8]; rfl
    have h2 : (wr j v a).sval i = if i = j then v else a.sval i := by rw [wr_sval]; rfl
    by_cases h : i = j
    · right; rw [h1]; simp [h]
    · left; rw [h1, h2]; simp [h]
  | newSrc v =>
    left; unfold newSrc ownS; split <;> simp [St.emit, fset_ne _ _ (Nat.ne_of_lt hi)]
  | newDer fn => unfold newDer ownS; split <;> exact K rfl rfl
  | record u s h => exact K (record_mem u s a).sver (record_mem u s a).sval
  | settle e => exact K (settle_rest e a).2.2.2.1 (settle_rest e a).2.2.2.2.1
  | drop e => exact K (drop_rest e a).2.2.2.1 (drop_rest e a).2.2.2.2.1
  | attach e => unfold attach; split <;> exact K rfl rfl
  | endD v => unfold endD; split <;> exact K rfl rfl
  | endE => unfold endE; repeat' split
            all_goals exact K rfl rfl
  | endErr => unfold endErr; repeat' split
              all_goals exact K rfl rfl
  | _ => exact K rfl rfl

theorem step_wv {fl : Bool} {a b : St MV} (m : Step cfg fl a b) : a.wv ≤ b.wv ∧ a.ns ≤ b.ns := by
  refine ⟨?_, steps_ns m.one⟩
  cases m with
  | wr j v hj => unfold wr; rw [(noteWrite_rest j _).2.2.2.2.2.2.2.2.2.1]; exact Nat.le_succ _
  | settle e => exact Nat.le_of_eq (settle_rest e a).2.2.1.symm
  | _ =>
    simp only [St.emit, newSrc, newDer, ownS, record, newEff, attach, beginD, beginE, endD, endE, endErr, kill, drop, prune, takeUsers,
      St.setE] <;> (repeat' split) <;> simp

/-- Between two states, a source has kept its version and its value, or it has got a version that did not exist before. -/
theorem later_val {i : Nat} {a b : St MV} (m : Later cfg a b) (hi : i < a.ns) :
    a.ns ≤ b.ns ∧ a.wv ≤ b.wv ∧ ((b.sver i = a.sver i ∧ b.sval i = a.sval i) ∨ a.wv < b.sver i) := by
  induction m with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, .inl ⟨rfl, rfl⟩⟩
  | step _ s ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨w1, w2⟩ := step_wv s
    refine ⟨Nat.le_trans h1 w2, Nat.le_trans h2 w1, ?_⟩
    rcases step_val s (Nat.lt_of_lt_of_le hi h1) with ⟨e1, e2⟩ | e
    · rw [e1, e2]; exact h3
    · right; omega
  | out _ x ih => exact ih
  | abandon _ ih => exact ih

/-- The value of a source has not changed if its version has not. (sec-reactivity-version-counter) -/
theorem later_same {i v : Nat} {a b : St MV} (hI : Inv a) (m : Later cfg a b) (hi : i < a.ns) (h1 : v = a.sver i) (h2 : v = b.sver i) :
    b.sval i = a.sval i := by
  rcases (later_val m hi).2.2 with ⟨_, h⟩ | h
  · exact h
  · have := hI.v.vle i; omega

/-! ### Code that does not start a run of the effect -/

/-- The change is not the start of a run of the effect `c`. -/
def NotStart (c : Nat) (a b : St MV) : Prop := ∀ r, b.log ≠ a.log ++ [.start r (.eff c)]

theorem ns0 {c : Nat} {a b : St MV} (h : b.log = a.log) : NotStart c a b := fun r hr => by
  rw [h] at hr; have := congrArg List.length hr; simp at this

theorem ns1 {c : Nat} {a b : St MV} {e : Ev MV} (h : b.log = a.log ++ [e]) (he : ∀ r, e ≠ .start r (.eff c)) : NotStart c a b := fun r hr => by
  rw [h] at hr; have := List.append_cancel_left hr; simp only [List.cons.injEq, and_true] at this; exact he r this

/-- **An operation keeps a property of the state** if every change that is not the start of a run of `c` keeps it, and every complete run of `c`
    does. The property need not hold while `c` runs. -/
theorem go_keeps {P : St MV → Prop} {c : Nat} (hs : ∀ fl a b, Step cfg fl a b → NotStart c a b → P a → P b)
    (hr : ∀ n fl st, P st → P (go cfg (n + 1) (.runE fl c) st).1) : ∀ (n : Nat) (t : MTask) (st : St MV), P st → P (go cfg n t st).1 := by
  intro n
  induction n with
  | zero => intro t st h; exact h
  | succ n G =>
    have A : ∀ {r : Res MV} {f : Out MV → St MV → Res MV}, P r.1 → (∀ o, P r.1 → P (f o r.1).1) → P (andThen r f).1 := by
      intro r f h1 h2; obtain ⟨s, o | o⟩ := r
      · exact h1
      · exact h2 o h1
    have D : ∀ e st, P st → P (drop e st) := fun e st h => hs false _ _ (.drop e) (ns0 (drop_rest e st).2.2.2.2.2) h
    have K : ∀ s e st, P st → P (kill s e st) := fun s e st h => hs false _ _ (.kill s e) (ns0 rfl) h
    have T : ∀ e st, P st → P (attach e st) := fun e st h => hs false _ _ (.attach e) (ns0 (by unfold attach; split <;> rfl)) h
    have R : ∀ u s st, st.has s = true → P st → P (record u s st) := by
      intro u s st hh h
      refine hs false _ _ (.record u s hh) ?_ h
      unfold record; split
      · exact ns1 rfl (by simp)
      · exact ns0 rfl
    have O : ∀ s (st : St MV), (ownS s st).log = st.log ∨ ∃ r, (ownS s st).log = st.log ++ [.own r s] := by
      intro s st; unfold ownS; split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    have O' : ∀ s (st st' : St MV), st.log = st'.log → NotStart c st' (ownS s st) := by
      intro s st st' e
      rcases O s st with h | ⟨r, h⟩
      · exact ns0 (h.trans e)
      · exact ns1 (h.trans (by rw [e])) (by simp)
    have W : ∀ i v st, i < st.ns → P st → P (wr i v st) := by
      intro i v st hi h
      refine hs false _ _ (.wr i v hi) (ns1 (e := .wrote st.ae i v) ?_ (by simp)) h
      unfold wr; rw [(noteWrite_rest i _).2.2.1]; rfl
    have N : ∀ {p p' : Prog MV} {st st' : St MV}, next cfg (go cfg n) p st = some (p', st') → P st → P st' := by
      intro p p' st st' e h
      cases p with
      | ret v => cases e
      | throw x => cases e
      | read u s k => simp only [next, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.2]; exact G _ st h
      | write u i v k =>
        simp only [next] at e
        split at e
        · cases e; exact h
        · split at e
          · rename_i hi
            split at e
            · cases e; exact h
            · have g := G (.eagers (eagerHits i st)) _ (W i v st hi h)
              split at e <;> (rename_i he; cases e; rw [he] at g; exact g)
          · cases e; exact h
      | mkSrc v k => simp only [next, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.2]; exact hs false _ _ (.newSrc v) (O' _ _ _ rfl) h
      | mkDer fn k => simp only [next, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.2]; exact hs false _ _ (.newDer fn) (O' _ _ _ rfl) h
      | mkEff kind fn k => simp only [next, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.2]; exact G _ st h
      | say v p => simp only [next, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.2]; exact hs false _ _ (.say v) (ns1 rfl (by simp)) h
    intro t st h
    by_cases ht : ∃ fl, t = .runE fl c
    · obtain ⟨fl, rfl⟩ := ht; exact hr n fl st h
    show P (body cfg (go cfg n) t st).1
    cases t with
    | exec p =>
      simp only [body]; split
      · rename_i p' st' e; exact G _ _ (N e h)
      · exact h
    | get u s =>
      simp only [body]; split
      · rename_i hh
        cases s with
        | src i => exact R u _ st hh h
        | der d => exact A (G _ st h) (fun o h' => R u _ _ (body_steps.steps_has (go_steps cfg n (.update d) st) hh) h')
      · exact h
    | update d =>
      simp only [body]; split
      · exact G _ st h
      · refine A (G _ st h) (fun o h' => ?_)
        split
        · exact G _ _ h'
        · exact h'
    | check ps =>
      cases ps with
      | nil => exact h
      | cons p ps =>
        simp only [body]; split
        · split
          · exact G _ st h
          · exact h
        · refine A (G _ st h) (fun o h' => ?_)
          split
          · exact G _ _ h'
          · exact h'
    | evalD d =>
      simp only [body]; split
      · exact h
      · refine hs false _ _ (.endD _) (ns0 (by unfold endD; split <;> rfl)) (G _ _ ?_)
        exact hs false _ _ (.beginD d) (ns1 rfl (by simp)) h
    | runE fl e =>
      have he : e ≠ c := fun hh => ht ⟨fl, by rw [hh]⟩
      simp only [body]; split
      · exact h
      · rename_i hc
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at hc
        have q := G (.exec (st.effs e).fn) _ (hs fl _ _ (.beginE e hc.2 hc.1) (ns1 rfl (by simp [he])) h)
        split
        · refine hs false _ _ .endE (ns0 ?_) q
          unfold endE; repeat' split
          all_goals rfl
        · refine hs false _ _ .endErr ?_ q
          unfold endErr; repeat' split
          · exact ns1 rfl (by simp)
          · exact ns0 rfl
          · exact ns0 rfl
    | mk kind fn =>
      simp only [body]; split
      · exact h
      · have h0 : P (newEff kind fn st) := hs false _ _ (.newEff kind fn) (ns0 rfl) h
        split
        · exact T _ _ h0
        · split
          · exact T _ _ (G _ _ h0)
          · exact K true _ _ (G _ _ h0)
    | eagers es =>
      cases es with
      | nil => exact h
      | cons e es => simp only [body]; exact A (G _ st h) (fun o h' => G _ _ h')
    | visit fl e =>
      have R : ∀ st, P st → P (go cfg n (.runE fl e) (if fl then kill false e st else st)).1 := by
        intro st h; cases fl
        · exact G _ st h
        · exact G _ _ (K false e st h)
      simp only [body]; split
      · exact D _ _ h
      · split
        · exact D _ _ h
        · exact R st h
        · refine A (G _ st h) (fun o h' => ?_)
          have S : ∀ st : St MV, P st → P (settleIf e o st) := by
            intro st h; unfold settleIf; split
            · exact h
            · exact hs false _ _ (.settle e) (ns0 (settle_rest e st).2.2.2.2.2) h
          split
          · exact S _ h'
          · exact R _ (S _ h')
    | trav es =>
      cases es with
      | nil => exact h
      | cons e es =>
        simp only [body]
        refine A ?_ (fun o h' => G _ _ h')
        split
        · exact G _ st h
        · exact h
    | users =>
      simp only [body]; split
      · exact h
      · exact A (G _ st h) (fun o h' => G _ _ h')
    | flush =>
      simp only [body]
      have h0 : P (prune st) := hs false _ _ .prune (ns0 rfl) h
      split
      · exact h0
      · refine A (G _ (prune st) h0) (fun o h' => ?_)
        split
        · exact G _ _ h'
        · exact A (G _ _ (hs false _ _ .takeUsers (ns0 rfl) h')) (fun o h'' => G _ _ h'')

/-! ### The last run -/

/-- The last run of the effect `c`: from the state `a`, in which it is live and not running, to the state `s`, in which it has just ended; since
    then nothing has started another run, and the state `st` is a later one. (sec-runeffect) -/
structure LastRun (c : Nat) (a s st : St MV) : Prop where
  inv : Inv a
  live : (a.effs c).dead = false
  run : a.runningRx (.eff c) = false
  ran : ∃ n fl o, (fl = true ∨ fresh (a.effs c) = true) ∧ go cfg (n + 1) (.runE fl c) a = (s, .ok o)
  later : Later cfg s st
  after : ∃ l, st.log = s.log ++ l ∧ ∀ r, .start r (.eff c) ∉ l
  fn : (st.effs c).fn = (a.effs c).fn
  deps : (st.effs c).deps = (s.effs c).deps

/-- What `last_run` states about an effect, as an invariant. -/
def Ran (c : Nat) (st : St MV) : Prop :=
  Inv st ∧ st.runningRx (.eff c) = false ∧
    (c < st.ne → (st.effs c).begun = true → (st.effs c).lost = false → ∃ a s, LastRun c a s st)

/-- Only the start of a run of `c` makes `c` run. -/
theorem step_run {fl : Bool} {c : Nat} {a b : St MV} (m : Step cfg fl a b) (hn : NotStart c a b) (h : a.runningRx (.eff c) = false) :
    b.runningRx (.eff c) = false := by
  have key : b.ne ≠ a.ne → b.runs = a.runs := by
    intro hh
    cases m with
    | newEff kind fn => rfl
    | newSrc v => exact absurd (by simp only [newSrc, (ownS_fields _ _).2.2.2.1]) hh
    | newDer v => exact absurd (by simp only [newDer, (ownS_fields _ _).2.2.2.1]) hh
    | record u s h => exact absurd (record_mem u s a).ne hh
    | wr j v h => exact absurd (by unfold wr; rw [(noteWrite_rest j _).2.2.2.2.2.2.1]; rfl) hh
    | settle e => exact absurd (settle_rest e a).1 hh
    | _ =>
      refine absurd ?_ hh
      simp only [St.emit, attach, beginD, beginE, endD, endE, endErr, kill, drop, prune, takeUsers, St.setE] <;> (repeat' split) <;> rfl
  by_cases he : b.ne = a.ne
  · rcases step_same m (.inr he) h with s | ⟨r, hr⟩
    · exact Bool.eq_false_iff.mpr (fun hc => by rw [s.run hc] at h; cases h)
    · exact absurd hr (hn r)
  · unfold St.runningRx at h ⊢; rw [key he]; exact h

theorem step_any {fl : Bool} {a b : St MV} (m : Step cfg fl a b) : Step cfg true a b := by
  cases fl
  · exact m.up
  · exact m

theorem ran_step {fl : Bool} {c : Nat} {a b : St MV} (m : Step cfg fl a b) (hn : NotStart c a b) (h : Ran c a) : Ran c b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨m.one.inv h1, step_run m hn h2, fun hc hb hl => ?_⟩
  by_cases ha : c < a.ne
  · rcases step_same m (.inl (Nat.ne_of_lt ha)) h2 with s | ⟨r, hr⟩
    · obtain ⟨x, y, L⟩ := h3 ha (s.begun ▸ hb) (s.lost ▸ hl)
      obtain ⟨l, e, hlen⟩ := step_one m
      obtain ⟨l0, e0, h0⟩ := L.after
      refine ⟨x, y, { L with
        later := .step L.later (step_any m), after := ⟨l0 ++ l, by rw [e, e0, List.append_assoc], fun r hr => ?_⟩
        fn := s.fn.trans L.fn, deps := s.deps.trans L.deps }⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact h0 r hr
      · refine hn r ?_
        cases l with
        | nil => cases hr
        | cons e l => cases l with
          | nil => rw [List.mem_singleton] at hr; rw [hr]; assumption
          | cons => simp at hlen
    · exact absurd hr (hn r)
  · rw [step_new m (Nat.le_of_not_lt ha) hc] at hb; cases hb

/-- A complete run of the effect, or a call of RunEffect that does not run it. -/
theorem ran_run {c n : Nat} {fl : Bool} {st : St MV} (h : Ran c st) : Ran c (go cfg (n + 1) (.runE fl c) st).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hc : (st.effs c).dead = false ∧ (fl = true ∨ fresh (st.effs c) = true)
  · obtain ⟨hd, hf⟩ := hc
    have sh := go_shape cfg (n + 1) (.runE fl c) st
    refine ⟨go_inv (n + 1) _ h1, (shape_running sh _).trans h2, fun _ _ hl => ⟨st, _, h1, hd, h2, ⟨n, fl, ?_⟩, .refl, ⟨[], by simp, by simp⟩, ?_, rfl⟩⟩
    · cases hq : (go cfg n (.exec (st.effs c).fn) (beginE c st)).2 with
      | ok o => exact ⟨.unit, hf, by rw [runE_eq hd hf, hq]⟩
      | error x =>
        exfalso
        have shq := go_shape cfg n (.exec (st.effs c).fn) (beginE c st)
        obtain ⟨G, rest, hg, hk, _⟩ := shq.cons (F := { id := st.nr, rx := .eff c, ae := some c, start := st.wv }) (rest := st.runs) rfl
        simp only [Run.key, Prod.mk.injEq] at hk
        rw [runE_eq hd hf, hq] at hl
        simp only [endErr, hg, hk.2.1, St.emit, fset_same] at hl
        cases hl
    · have s := fn_kept (go_steps cfg (n + 1) (.runE fl c) st) (live_lt h1 hd)
      exact s
  · have : go cfg (n + 1) (.runE fl c) st = (st, .ok .unit) := by
      show body cfg _ _ _ = _
      have : ((st.effs c).dead || !(fl || fresh (st.effs c))) = true := by
        cases hd : (st.effs c).dead <;> cases fl <;> cases hq : fresh (st.effs c) <;> simp_all
      simp only [body, this, ite_true]
    rw [this]; exact ⟨h1, h2, h3⟩
where
  fn_kept {fl : Bool} {c : Nat} {a b : St MV} (h : Steps cfg fl a b) (hc : c < a.ne) : (b.effs c).fn = (a.effs c).fn := by
    have F : ∀ (a : St MV) (x : Nat) (r : ER MV), r.fn = (a.effs x).fn → (fset a.effs x r c).fn = (a.effs c).fn :=
      fun a x r h => fset_same_fields (·.fn) a.effs x r h c
    have one : ∀ {a b : St MV}, Step cfg fl a b → c < a.ne → (b.effs c).fn = (a.effs c).fn := by
      intro a b m hc
      cases m with
      | say | prune | takeUsers | beginD => rfl
      | newSrc | newDer => simp only [newSrc, newDer, (ownS_fields _ _).2.2.1]
      | newEff kind fn => simp [newEff, fset_ne _ _ (Nat.ne_of_lt hc)]
      | attach e => unfold attach; split <;> first | exact F _ _ _ (by rfl) | rfl
      | record u s h => rw [(record_mem u s a).effs]
      | wr j v => unfold wr; rw [(noteWrite_rest j _).1, mark_effs]; split <;> rfl
      | beginE e => exact F a e { a.effs e with status := .clean, begun := true, lost := false } rfl
      | endD => unfold endD; split <;> rfl
      | endE => unfold endE; repeat' split
                all_goals first | rfl | exact F _ _ _ (by rfl)
      | endErr => unfold endErr; repeat' split
                  all_goals first | rfl | exact F _ _ _ (by rfl)
      | kill self e => simp only [kill]; split <;> rfl
      | drop e => unfold drop; split <;> rfl
      | settle e =>
        unfold settle; split
        · unfold drop; split <;> exact F a e { a.effs e with status := .clean } rfl
        · rfl
    induction h with
    | refl => rfl
    | snoc h s ih => exact (one s (Nat.lt_of_lt_of_le hc h.kind.1)).trans ih

theorem ran_go {c : Nat} (n : Nat) (t : MTask) (st : St MV) (h : Ran c st) : Ran c (go cfg n t st).1 :=
  go_keeps (fun _ _ _ m hn h => ran_step m hn h) (fun _ _ _ h => ran_run h) n t st h

/-- An event of the log that is not the start of a run changes nothing. -/
theorem ran_out {c : Nat} {st : St MV} (h : Ran c st) (x : Option (Err MV)) : Ran c (st.emit (.out x)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨emit_inv h1 x, h2, fun a b d => ?_⟩
  obtain ⟨x', y, L⟩ := h3 a b d
  obtain ⟨l, e, hl⟩ := L.after
  exact ⟨x', y, { L with later := .out L.later x, after := ⟨l ++ [.out x], by simp [St.emit, e], fun r hr => by simp at hr; exact hl r hr⟩ }⟩

theorem ran_act {c : Nat} (H : Host) (n : Nat) (x : Act) {st : St MV} (h : Ran c st) : Ran c (act H n st x) := by
  cases x with
  | code p => exact ran_out (ran_go n _ _ h) _
  | frame now os => exact ran_out (ran_go n _ _ h) _
  | destroy e => exact ran_step (fl := false) (.kill true e) (ns0 rfl) h
  | flush =>
    have g := ran_go n .flush st h
    show Ran c (step cfg n .flush st)
    simp only [step]; split <;> (rename_i he; rw [he] at g)
    · exact ran_out g _
    · rename_i s x
      refine ran_out ?_ _
      obtain ⟨h1, h2, h3⟩ := g
      refine ⟨abandon_inv h1, h2, fun a b d => ?_⟩
      have a : c < s.ne := a
      rw [abandon_effs] at b d
      split at d
      · cases d
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ite_false] at b
        obtain ⟨x', y, L⟩ := h3 a b d
        obtain ⟨l, e, hl⟩ := L.after
        exact ⟨x', y, { L with
          later := .abandon L.later, after := ⟨l ++ (s.sched ++ s.coll).map .fail, by rw [← List.append_assoc, ← e]; rfl, fun r hr => by
            rcases List.mem_append.mp hr with hr | hr
            · exact hl r hr
            · obtain ⟨_, _, e⟩ := List.mem_map.mp hr; cases e⟩
          fn := by rw [abandon_effs]; simp only [hc, Bool.false_eq_true, ite_false]; exact L.fn
          deps := by rw [abandon_effs]; simp only [hc, Bool.false_eq_true, ite_false]; exact L.deps }⟩

theorem ran_acts {c : Nat} (H : Host) (n : Nat) : ∀ (as : List Act) {st : St MV}, Ran c st → Ran c (acts H n as st)
  | [], _, h => h
  | x :: as, _, h => ran_acts H n as (ran_act H n x h)

/-- **What an effect did last is one complete run of its function.** In every state that a program reaches, an effect that has run, and whose last
    run did not throw and was not dropped with a flush, has a last run (`LastRun`). (sec-runeffect, sec-updatereaction) -/
theorem last_run {H : Host} {st : St MV} (h : Reach H st) (c : Nat) : Ran c st := by
  induction h with
  | init => exact ⟨init_inv cfg, rfl, fun hc => absurd hc (Nat.not_lt_zero _)⟩
  | act _ n x ih => exact ran_act H n x ih

theorem acts_append (H : Host) (n : Nat) (as bs : List Act) (st : St MV) : acts H n (as ++ bs) st = acts H n bs (acts H n as st) := by
  simp only [acts, List.foldl_append]

theorem act_later (H : Host) (n : Nat) (x : Act) (st : St MV) : Later cfg st (act H n st x) := by
  cases x with
  | code p => exact step_later (cf := cfg) n (.handler p) st
  | flush => exact step_later (cf := cfg) n .flush st
  | frame now os => exact step_later (cf := cfg) n (.handler (poke H.clock (.js (.num now)) (frameP H now os))) st
  | destroy e => exact .step .refl (.kill true e)

theorem acts_later (H : Host) (n : Nat) (as : List Act) (st : St MV) : Later cfg st (acts H n as st) := by
  induction as generalizing st with
  | nil => exact .refl
  | cons x as ih => exact (act_later H n x st).trans (ih _)

theorem act_nil (H : Host) (n : Nat) (x : Act) {st : St MV} (h : st.runs = []) : (act H n st x).runs = [] := by
  cases x with
  | code p => exact (go_shape cfg n _ st).nil h
  | frame now os => exact (go_shape cfg n _ st).nil h
  | destroy e => exact h
  | flush =>
    have := (go_shape cfg n .flush st).nil h
    show (step cfg n .flush st).runs = []
    simp only [step]; split <;> (rename_i he; rw [he] at this; exact this)

theorem acts_nil (H : Host) (n : Nat) : ∀ (as : List Act) {st : St MV}, st.runs = [] → (acts H n as st).runs = []
  | [], _, h => h
  | x :: as, _, h => acts_nil H n as (act_nil H n x h)

/-- Between two actions no reaction is running. -/
theorem reach_nil {H : Host} {st : St MV} (h : Reach H st) : st.runs = [] := by
  induction h with
  | init => rfl
  | act _ n x ih => exact act_nil H n x ih

/-- The state after more actions is a state that a program reaches. -/
theorem reach_acts {H : Host} (n : Nat) : ∀ (as : List Act) {st : St MV}, Reach H st → Reach H (acts H n as st)
  | [], _, h => h
  | x :: as, _, h => reach_acts n as (h.act n x)

theorem reach_inv {H : Host} {st : St MV} (h : Reach H st) : Inv st := (last_run h 0).1

/-! ### A changed value makes the effect run again -/

/-- What becomes of the effect `c` and the source `i` after a state: as `Waits`, or neither the effect nor the source has changed. -/
def Watch (st0 : St MV) (c i : Nat) (b : St MV) : Prop :=
  Waits st0.log c i b ∨ (∃ l, b.log = st0.log ++ l) ∧ b.sval i = st0.sval i ∧ c < b.ne ∧ i < b.ns ∧ (b.effs c).kind ≠ .eager ∧ (b.effs c).lost = false ∧
    b.runningRx (.eff c) = false ∧ hasSig (b.effs c).deps (.src i) = true

theorem waits_step {fl : Bool} {log0 : List (Ev MV)} {c i : Nat} {a b : St MV} (m : Step cfg fl a b) (hI : Inv a) (h : Waits log0 c i a) :
    Waits log0 c i b := later_waits (.step .refl (step_any m)) hI h

theorem later_watch {st0 : St MV} {c i : Nat} {b : St MV} (m : Later cfg st0 b) (hI : Inv st0) (h : Watch st0 c i st0) : Watch st0 c i b := by
  induction m with
  | refl => exact h
  | @step a b m s ih =>
    have hI' := m.inv hI
    rcases ih with h | ⟨⟨l, e⟩, h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl (waits_step s hI' h)
    · obtain ⟨l', e'⟩ := step_log s
      have el : b.log = st0.log ++ (l ++ l') := by rw [e', e, List.append_assoc]
      rcases step_same s (.inl (Nat.ne_of_lt h2)) h6 with S | ⟨r, hr⟩
      · have hd : hasSig (b.effs c).deps (.src i) = true := by rw [S.deps]; exact h7
        have hr : b.runningRx (.eff c) = false := Bool.eq_false_iff.mpr (fun hc => by rw [S.run hc] at h6; cases h6)
        have hw := (step_wv s).2
        rcases step_val s h3 with ⟨_, v2⟩ | v
        · exact .inr ⟨⟨_, el⟩, v2.trans h1, Nat.lt_of_lt_of_le h2 S.ne, Nat.lt_of_lt_of_le h3 hw, S.kind ▸ h4, S.lost.trans h5, hr, hd⟩
        · obtain ⟨p, hp, hq⟩ := hasSig_iff.mp hd
          refine .inl ⟨_, el, .inr (.inr (.inr ⟨Nat.lt_of_lt_of_le h2 S.ne, Nat.lt_of_lt_of_le h3 hw, S.kind ▸ h4, S.lost.trans h5, hr, p, hp, hq, ?_⟩))⟩
          rw [v]; exact Nat.lt_succ_of_le (hI'.v.depv c p (S.deps ▸ hp) i hq)
      · exact .inl ⟨_, el, .inl ⟨r, by rw [hr, e, List.append_assoc] at el; rw [← List.append_cancel_left el]; simp⟩⟩
  | @out b m x ih =>
    rcases ih with h | ⟨⟨l, e⟩, h⟩
    · exact .inl (later_waits (cf := cfg) (.out .refl x) (m.inv hI) h)
    · exact .inr ⟨⟨l ++ [.out x], by simp [St.emit, e]⟩, h⟩
  | @abandon b m ih =>
    rcases ih with h | ⟨⟨l, e⟩, h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl (later_waits (cf := cfg) (.abandon .refl) (m.inv hI) h)
    · by_cases hc : (b.sched ++ b.coll).contains c = true
      · exact .inl ⟨l ++ (b.sched ++ b.coll).map .fail, by simp [abandon, e],
          .inr (.inr (.inl (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.contains_iff_mem.mp hc, rfl⟩))))⟩
      · have hr : (abandon b).effs c = b.effs c := by rw [abandon_effs]; simp only [hc, Bool.false_eq_true, ite_false]
        exact .inr ⟨⟨l ++ (b.sched ++ b.coll).map .fail, by simp [abandon, e]⟩, h1, h2, h3, by rw [hr]; exact h4, by rw [hr]; exact h5, h6,
          by rw [hr]; exact h7⟩

/-- **A reaction runs again when the value of a source that it has read changes, whatever changes it** (sec-markreactions, sec-flushbatch): `st` is a
    state in which the live effect `c` is not running and has the source `i` among its dependencies; `s1` is any later state outside every run, in
    which the source has another value, after any code, frames and flushes; and a flush of `s1` completes. Then a run of `c`
    has started since `st`, unless `c` was destroyed, or a run of it or the flush that would have run it ended with an exception. -/
theorem changed_reruns {n : Nat} {st s1 s2 : St MV} {o : Out MV} {i c : Nat} (h : Inv st) (hi : i < st.ns) (hd : (st.effs c).dead = false)
    (hk : (st.effs c).kind ≠ .eager) (hl : (st.effs c).lost = false) (hr : st.runningRx (.eff c) = false)
    (hc : hasSig (st.effs c).deps (.src i) = true) (hs : Later cfg st s1) (hv : s1.sval i ≠ st.sval i) (hid : s1.runs = [])
    (hf : go cfg n .flush s1 = (s2, .ok o)) :
    ∃ l, s2.log = st.log ++ l ∧ ((∃ r, Ev.start r (.eff c) ∈ l) ∨ (s2.effs c).dead = true ∨ Ev.fail c ∈ l) := by
  have w : Watch st c i s1 := later_watch hs h (.inr ⟨⟨[], by simp⟩, rfl, live_lt h hd, hi, hk, hl, hr, hc⟩)
  have hfl : Later cfg s1 s2 := by have := (go_steps cfg n .flush s1).later; rw [hf] at this; exact this
  rcases w with w | ⟨_, w, _⟩
  · obtain ⟨l, e, H⟩ := later_waits hfl (hs.inv h) w
    refine ⟨l, e, ?_⟩
    rcases H with H | ⟨_, H⟩ | H | H
    · exact .inl H
    · exact .inr (.inl H)
    · exact .inr (.inr H)
    · obtain ⟨_, _, x3, x4, _, q, x6, x7, x8⟩ := H
      cases hdead : (s2.effs c).dead with
      | true => exact .inr (.inl rfl)
      | false => exact absurd ((flushed_current (hs.inv h) hid hf hdead x3 x4).2 q x6 i x7) (Nat.ne_of_lt x8)
  · exact absurd w hv

/-! ### Destroyed effects -/

/-- Only a live effect starts a run. -/
theorem starts_live {fl : Bool} {c : Nat} {a b : St MV} (m : Step cfg fl a b) : NotStart c a b ∨ (a.effs c).dead = false := by
  have O : ∀ s (x : St MV), x.log = a.log → NotStart c a (ownS s x) := by
    intro s x e; unfold ownS; split
    · exact ns1 (e := .own _ s) (by simp only [St.emit]; rw [e]) (by simp)
    · exact ns0 e
  cases m with
  | beginE e h hd =>
    by_cases he : e = c
    · subst he; exact .inr hd
    · exact .inl (ns1 rfl (by simp [he]))
  | say v => exact .inl (ns1 rfl (by simp))
  | beginD d => exact .inl (ns1 rfl (by simp))
  | newEff | kill | prune | takeUsers => exact .inl (ns0 rfl)
  | newSrc v => exact .inl (O _ _ rfl)
  | newDer fn => exact .inl (O _ _ rfl)
  | attach e => exact .inl (ns0 (by unfold attach; split <;> rfl))
  | record u s h =>
    left; unfold record; split
    · exact ns1 rfl (by simp)
    · exact ns0 rfl
  | wr i v => left; refine ns1 (e := .wrote a.ae i v) ?_ (by simp); unfold wr; rw [(noteWrite_rest i _).2.2.1]; rfl
  | endD => left; refine ns0 ?_; unfold endD; split <;> rfl
  | endE => left; refine ns0 ?_; unfold endE; repeat' split
            all_goals rfl
  | endErr => left; unfold endErr; repeat' split
              all_goals first | exact ns0 rfl | exact ns1 rfl (by simp)
  | drop e => exact .inl (ns0 (drop_rest e a).2.2.2.2.2)
  | settle e => exact .inl (ns0 (settle_rest e a).2.2.2.2.2)

/-- **A destroyed effect never runs again** (sec-destroyeffect): no run of it starts after it has been destroyed, whatever happens. -/
theorem dead_never_runs {c : Nat} {a b : St MV} (m : Later cfg a b) (hc : c < a.ne) (hd : (a.effs c).dead = true) (hr : a.runningRx (.eff c) = false) :
    (b.effs c).dead = true ∧ ∃ l, b.log = a.log ++ l ∧ ∀ r, .start r (.eff c) ∉ l := by
  have : c < b.ne ∧ (b.effs c).dead = true ∧ b.runningRx (.eff c) = false ∧ ∃ l, b.log = a.log ++ l ∧ ∀ r, .start r (.eff c) ∉ l := by
    induction m with
    | refl => exact ⟨hc, hd, hr, [], by simp, by simp⟩
    | @step x y m s ih =>
      obtain ⟨h1, h2, h3, l, e, h4⟩ := ih
      have hns : NotStart c x y := (starts_live s).resolve_right (by rw [h2]; simp)
      obtain ⟨g1, g2⟩ := step_dead s h1 h2
      obtain ⟨l', e', hlen⟩ := step_one s
      refine ⟨g1, g2, step_run s hns h3, l ++ l', by rw [e', e, List.append_assoc], fun r hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact h4 r hq
      · refine hns r ?_
        cases l' with
        | nil => cases hq
        | cons e l => cases l with
          | nil => rw [List.mem_singleton] at hq; rw [hq]; assumption
          | cons => simp at hlen
    | out _ x ih =>
      obtain ⟨h1, h2, h3, l, e, h4⟩ := ih
      exact ⟨h1, h2, h3, l ++ [.out x], by simp [St.emit, e], fun r hq => by simp at hq; exact h4 r hq⟩
    | @abandon x _ ih =>
      obtain ⟨h1, h2, h3, l, e, h4⟩ := ih
      refine ⟨h1, by rw [abandon_effs]; split <;> exact h2, h3, l ++ (x.sched ++ x.coll).map .fail, by rw [← List.append_assoc, ← e]; rfl, fun r hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact h4 r hq
      · obtain ⟨_, _, e⟩ := List.mem_map.mp hq; cases e
  exact ⟨this.2.1, this.2.2.2⟩

/-- The effect `x` is below the effect `p`: `p` is its parent, or the effect of its parent is below `p`. (sec-reactivity-effect-tree) -/
inductive Under (st : St MV) (p : Nat) : Nat → Nat → Prop
  | child {x : Nat} (h : (st.effs x).parent = some p) : Under st p 1 x
  | step {x y n : Nat} (h : (st.effs x).parent = some y) (u : Under st p n y) : Under st p (n + 1) x

theorem under_below {st : St MV} {p n x : Nat} (u : Under st p n x) : ∀ m, n ≤ m → below st p m x = true := by
  induction u with
  | child h => intro m hm; cases m with | zero => omega | succ m => simp [below, h]
  | step h _ ih => intro m hm; cases m with | zero => omega | succ m => simp [below, h, ih m (by omega)]

/-- **DestroyEffect destroys the effect and everything below it, and DestroyEffectChildren everything below it** (sec-destroyeffect), at any depth. -/
theorem kill_under {st : St MV} {self : Bool} {p n x : Nat} (hr : st.runningRx (.eff x) = false) (hx : Under st p n x ∧ n ≤ st.ne ∨ self = true ∧ x = p) :
    ((kill self p st).effs x).dead = true := by
  have : ((self && decide (x = p) || below st p st.ne x) && !st.runningRx (.eff x)) = true := by
    rw [hr]
    rcases hx with ⟨u, hn⟩ | ⟨rfl, rfl⟩
    · simp [under_below u _ hn]
    · simp
  simp only [kill, this, ite_true]

end Pkg21StdlibMotion12
end SvelteStdlib
