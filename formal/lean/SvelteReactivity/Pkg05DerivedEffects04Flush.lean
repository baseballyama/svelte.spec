/-
  Annex D.1, package 05-derived-effects-04: a flush runs every effect whose dependencies have changed, whether or not
  the derived that owns it is connected (sec-flushbatch, sec-traverseeffecttree, sec-isdirty). The argument: a flush
  ends with a round in which no function was called and nothing changed (`Still`), and in such a round the checks of
  the visited effects found every dependency up to date.

  Clause references: those of `Pkg05DerivedEffects04Machine.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04Owned

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {lv : Nat}

/-- No function of a derived or effect was called, and no signal got a new version. -/
def Still (a b : St V) : Prop := b.nr = a.nr ∧ b.wv = a.wv

theorem Still.split {a b c : St V} (m1 : Mono a b) (m2 : Mono b c) (h : Still a c) : Still a b ∧ Still b c := by
  have := m1.nr; have := m2.nr; have := m1.wv; have := m2.wv
  obtain ⟨h1, h2⟩ := h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- What a state keeps when nothing runs and `Still` holds. -/
structure Keep (a b : St V) : Prop where
  runs : b.runs = []
  nd : a.nd ≤ b.nd
  ne : a.ne ≤ b.ne
  ver : ∀ i, b.sver i = a.sver i
  der : ∀ d, d < a.nd → (b.ders d).val = (a.ders d).val ∧ (b.ders d).ver = (a.ders d).ver ∧ (b.ders d).deps = (a.ders d).deps ∧
    (b.ders d).owner = (a.ders d).owner
  kind : ∀ e, e < a.ne → (b.effs e).kind = (a.effs e).kind
  dead : ∀ e, e < a.ne → (a.effs e).dead = true → (b.effs e).dead = true
  deps : ∀ e, e < a.ne → (b.effs e).deps = [] ∨ ((b.effs e).deps = (a.effs e).deps ∧ (b.effs e).pending = (a.effs e).pending)

theorem Keep.refl {a : St V} (h : a.runs = []) : Keep a a :=
  ⟨h, Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ h => h, fun _ _ => .inr ⟨rfl, rfl⟩⟩

theorem Keep.trans {a b c : St V} (h1 : Keep a b) (h2 : Keep b c) : Keep a c := by
  refine ⟨h2.runs, Nat.le_trans h1.nd h2.nd, Nat.le_trans h1.ne h2.ne, fun i => (h2.ver i).trans (h1.ver i), fun d hd => ?_,
    fun e he => (h2.kind e (Nat.lt_of_lt_of_le he h1.ne)).trans (h1.kind e he),
    fun e he h => h2.dead e (Nat.lt_of_lt_of_le he h1.ne) (h1.dead e he h), fun e he => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h1.der d hd
    obtain ⟨b1, b2, b3, b4⟩ := h2.der d (Nat.lt_of_lt_of_le hd h1.nd)
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩
  · rcases h2.deps e (Nat.lt_of_lt_of_le he h1.ne) with h | ⟨h, h'⟩
    · exact .inl h
    · rcases h1.deps e he with k | ⟨k, k'⟩
      · exact .inl (h.trans k)
      · exact .inr ⟨h.trans k, h'.trans k'⟩

theorem mic_keep {a b : St V} (m : Mic cf lv a b) (hr : a.runs = []) (h : Still a b) : Keep a b := by
  have M := mic_monoS m
  obtain ⟨hnr, hwv⟩ := h
  have own : ∀ (tr : Bool) (s : Sig) (st : St V), st.runs = [] → ownS tr s st = st := by
    intro tr s st h; unfold ownS; split
    · rename_i h'; rw [h] at h'; cases h'
    · rfl
  have hdeps : ∀ e, e < a.ne → (b.effs e).deps = [] ∨ ((b.effs e).deps = (a.effs e).deps ∧ (b.effs e).pending = (a.effs e).pending) := by
    intro e he
    rcases mic_eff m e he with ⟨s1, _, _, s4, _⟩ | ⟨_, _, s⟩ | s | ⟨_, _, s2, _, s4, _⟩ | ⟨_, _, s2, s3, _⟩ | ⟨_, _, _, s3, _⟩
    · exact .inr ⟨s1, s4⟩
    · omega
    · unfold running at s; rw [hr] at s; cases s
    · exact .inr ⟨s2, s4⟩
    · exact s2.imp id (fun s2 => ⟨s2, s3⟩)
    · exact .inl s3
  have K : b.runs = [] → (∀ i, b.sver i = a.sver i) → (∀ d, d < a.nd → (b.ders d).val = (a.ders d).val ∧ (b.ders d).ver = (a.ders d).ver ∧
      (b.ders d).deps = (a.ders d).deps ∧ (b.ders d).owner = (a.ders d).owner) → Keep a b :=
    fun h1 h2 h3 => ⟨h1, M.nd, M.ne, h2, h3, M.kind, M.dead, hdeps⟩
  have same : ∀ d, d < a.nd → (a.ders d).val = (a.ders d).val ∧ (a.ders d).ver = (a.ders d).ver ∧
      (a.ders d).deps = (a.ders d).deps ∧ (a.ders d).owner = (a.ders d).owner := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  have D : ∀ (x : Nat) (r : DR V), b.ders = fset a.ders x r → r.val = (a.ders x).val → r.ver = (a.ders x).ver → r.deps = (a.ders x).deps →
      r.owner = (a.ders x).owner → ∀ d, d < a.nd → (b.ders d).val = (a.ders d).val ∧ (b.ders d).ver = (a.ders d).ver ∧
      (b.ders d).deps = (a.ders d).deps ∧ (b.ders d).owner = (a.ders d).owner := by
    intro x r hb h1 h2 h3 h4 d _
    rw [hb]
    by_cases hx : d = x
    · subst hx; rw [fset_same]; exact ⟨h1, h2, h3, h4⟩
    · rw [fset_ne _ _ hx]; exact ⟨rfl, rfl, rfl, rfl⟩
  cases m with
  | setSrc i v => exact absurd hwv (Nat.succ_ne_self _)
  | newSrc tr v =>
    have he := own tr (.src a.ns) { a with sval := fset a.sval a.ns v, ns := a.ns + 1 } hr
    unfold newSrc at K ⊢; rw [he] at K ⊢; exact K hr (fun _ => rfl) same
  | newDer tr fn ae =>
    have he := own tr (.der a.nd) { a with ders := fset a.ders a.nd { fn := fn, owner := ae }, nd := a.nd + 1 } hr
    unfold newDer at K ⊢; rw [he] at K ⊢
    refine K hr (fun _ => rfl) (fun d hd => ?_)
    dsimp only; rw [fset_ne _ _ (by omega)]; exact ⟨rfl, rfl, rfl, rfl⟩
  | newEff kind fn c hv =>
    refine K hr (fun _ => rfl) ?_
    unfold newEff at D ⊢; dsimp only [St.emit] at D ⊢
    cases hm : makerOf c a with
    | none => exact same
    | some x =>
      dsimp only; split
      · exact same
      · rename_i hk; rw [hm] at D; dsimp only at D; rw [ite_eq_right hk] at D
        exact D x _ rfl rfl rfl rfl rfl
  | attach p x hx => unfold attach at K ⊢; split at K <;> exact K hr (fun _ => rfl) same
  | track s => unfold track at K ⊢; rw [hr] at K ⊢; exact K hr (fun _ => rfl) same
  | stamp s => exact K (by simp [stampS, hr, onTop]) (fun _ => rfl) same
  | beginD d ho => exact absurd hnr (Nat.succ_ne_self _)
  | beginE x hm hd ht => exact absurd hnr (Nat.succ_ne_self _)
  | commitE x F rest hc hx hcn => rw [hr] at hc; cases hc
  | commitD d F rest hc hx => rw [hr] at hc; cases hc
  | popRun => exact K (by simp [popRun, hr]) (fun _ => rfl) same
  | setVal d r hd =>
    by_cases hs : sameVal cf (a.ders d).val r = true
    · unfold setVal at K ⊢; rw [ite_eq_left hs] at K ⊢; exact K hr (fun _ => rfl) same
    · unfold setVal at hwv; rw [ite_eq_right hs] at hwv; exact absurd hwv (Nat.succ_ne_self _)
  | addReact rx s =>
    cases s with
    | src i => exact K hr (fun _ => rfl) same
    | der k =>
      by_cases hs : (a.ders k).reacts.contains rx = true
      · unfold addReact at K ⊢; dsimp only at K ⊢; rw [ite_eq_left hs] at K ⊢; exact K hr (fun _ => rfl) same
      · unfold addReact at K D ⊢; dsimp only at K D ⊢; rw [ite_eq_right hs] at K D ⊢
        exact K hr (fun _ => rfl) (D k _ rfl rfl rfl rfl rfl)
  | delReact rx k => exact K hr (fun _ => rfl) (D k _ rfl rfl rfl rfl rfl)
  | disconnect k => exact K hr (fun _ => rfl) (D k _ rfl rfl rfl rfl rfl)
  | connect x => exact K hr (fun _ => rfl) (D x _ rfl rfl rfl rfl rfl)
  | setTd x F rest p hc hx hd => rw [hr] at hc; cases hc
  | endDead x F rest hc hx hd => rw [hr] at hc; cases hc
  | markDead x ht hy _ => unfold markDead at K ⊢; split at K <;> (rename_i hd; simp only [hd]; exact K hr (fun _ => rfl) same)
  | popOwned x e hd => exact K hr (fun _ => rfl) (D x _ rfl rfl rfl rfl rfl)
  | _ => exact K hr (fun _ => rfl) same

theorem steps_keep {a b : St V} (h : Steps cf lv a b) (hr : a.runs = []) (hs : Still a b) : Keep a b := by
  induction h with
  | refl => exact .refl hr
  | snoc h m ih =>
    obtain ⟨s1, s2⟩ := hs.split h.monoS (mic_monoS m)
    have k := ih s1
    exact k.trans (mic_keep m k.runs s2)

/-- A call of the function of an effect is counted. -/
theorem start_counts {a b : St V} (h : Steps cf lv a b) {e r : Nat} (hn : New a b (.start e r)) : a.nr < b.nr := by
  induction h with
  | refl => exact absurd hn New.irrefl
  | @snoc b c h m ih =>
    have M := mic_monoS m
    rcases New.split h.monoS M hn with h' | h'
    · exact Nat.lt_of_lt_of_le (ih h') M.nr
    · refine Nat.lt_of_le_of_lt h.monoS.nr ?_
      cases m with
      | beginE e hm hd ht => exact Nat.lt_succ_self _
      | beginD d ho => exact Nat.lt_succ_self _
      | endDead x F rest hc hx hd =>
        obtain ⟨l, hl, hx⟩ := h'
        have hl : l = [.ended x F.id true] ++ [.td x] := (List.append_cancel_left (hl.symm.trans (List.append_assoc _ _ _)))
        subst hl; simp at hx
      | newSrc tr v =>
        obtain ⟨l, hl, hx⟩ := h'
        unfold newSrc ownS at hl; split at hl
        · have := List.append_cancel_left hl; subst this; simp at hx
        · have : l = [] := by simpa using hl.symm
          subst this; cases hx
      | newDer tr fn ae =>
        obtain ⟨l, hl, hx⟩ := h'
        unfold newDer ownS at hl; split at hl
        · have := List.append_cancel_left hl; subst this; simp at hx
        · have : l = [] := by simpa using hl.symm
          subst this; cases hx
      | note x hp =>
        obtain ⟨l, hl, hx⟩ := h'
        have := List.append_cancel_left hl; subst this
        rw [← List.mem_singleton.mp hx] at hp; cases hp
      | attach p x hx =>
        obtain ⟨l, hl, hx⟩ := h'
        unfold attach at hl; split at hl <;> (have : l = [] := by simpa [St.setE] using hl.symm) <;> (subst this; cases hx)
      | track s =>
        obtain ⟨l, hl, hx⟩ := h'
        unfold track at hl; split at hl
        · have : l = [] := by simpa using hl.symm
          subst this; cases hx
        · have := List.append_cancel_left hl; subst this; simp at hx
      | commitE x F rest hc hx hcn =>
        obtain ⟨l, hl, hx⟩ := h'
        unfold commitE at hl; split at hl <;> (have : l = [] := by simpa [St.setE] using hl.symm) <;> (subst this; cases hx)
      | setVal d r hd =>
        obtain ⟨l, hl, hx⟩ := h'
        unfold setVal at hl; split at hl <;> (have : l = [] := by simpa [St.setD] using hl.symm) <;> (subst this; cases hx)
      | addReact rx s =>
        obtain ⟨l, hl, hx⟩ := h'
        have hl' : (addReact rx s b).log = b.log := by unfold addReact; repeat' split
                                                       all_goals rfl
        rw [hl'] at hl; have : l = [] := by simpa using hl.symm
        subst this; cases hx
      | markDead x ht hy _ =>
        obtain ⟨l, hl, hx⟩ := h'
        unfold markDead at hl; split at hl
        · have : l = [] := by simpa using hl.symm
          subst this; cases hx
        · have := List.append_cancel_left hl; subst this; simp at hx
      | _ =>
        obtain ⟨l, hl, hx⟩ := h'
        first
          | (have := List.append_cancel_left hl; subst this; simp at hx; done)
          | (have : l = [] := by simpa [popRun, stampS, commitD, delReact, St.setD, St.setE, endRec, clearKids, detach, clearDeps, popOwned, beginRound, endTrav, reach] using hl.symm
             subst this; cases hx)

/-! ### IsDirty when nothing runs -/

/-- An evaluation calls the function, unless the owner of the derived is destroyed. -/
theorem evalD_counts {n : Nat} {c : Ctx} {d : Nat} {st st' : St V} {o : Out V} (hi : InvE st) (hd : d < st.nd)
    (h : go cf n (.evalD c d) st = (st', .ok o)) : st.nr < st'.nr ∨ Fresh true st' (.der d) := by
  cases n with
  | zero => cases h
  | succ n =>
    change body cf (go cf n) (.evalD c d) st = _ at h
    unfold body at h; dsimp only at h
    split at h
    · rename_i hq
      cases h
      simp only [Bool.and_eq_true] at hq
      exact .inr (.frozen d hd rfl hq.1.2 hq.2)
    split at h
    · cases h
    left
    obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
    have k0 : Ok cf 0 st (st.emit (.renew d)) := noteOk st rfl
    have k1 := k0.trans (go_ok h1 (k0.inv hi) trivial)
    have ho := go_post h1 (k0.inv hi) trivial
    have m2 : Mic cf 0 s1 (beginD d s1) := .beginD d ho
    have i2 := mic_invE m2 (k1.inv hi)
    have k3 := (go_good cf n (.exec (ctxD c (st.ders d).owner d) (st.ders d).fn) _ i2 trivial).1
    generalize go cf n (.exec (ctxD c (st.ders d).owner d) (st.ders d).fn) (beginD d s1) = q at k3 h
    split at h
    · cases h
    · rename_i F rest hF
      have h0 : st.nr < q.1.nr := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le k1.steps.monoS.nr) k3.steps.monoS.nr
      obtain ⟨o4, s4, h4, h⟩ := andThen_eq h
      have hrx : F.rx = .der d := by
        obtain ⟨F', rest', hF', _, hx', _⟩ := shape_top (F0 := { id := s1.nr, rx := .der d }) (rest0 := s1.runs) rfl k3.shape
        rw [hF] at hF'; cases hF'; exact hx'
      have mc : Mic cf 0 q.1 (commitD d F q.1) := .commitD d F rest hF hrx
      have i4 := mic_invE mc (k3.inv i2)
      have h5 : q.1.nr ≤ s4.nr := by
        have := congrArg Prod.fst h4; dsimp only at this; rw [← this]
        show q.1.nr ≤ (_ : St V).nr
        unfold popRun; dsimp only
        split
        · have k := addReacts_ok (cf := cf) (lv := 0) (.der d) (F.acc.map (·.1)) (commitD d F q.1)
          exact Nat.le_trans k.steps.monoS.nr (go_good cf n (.drop _ _ _) _ (k.inv i4) trivial).1.steps.monoS.nr
        · exact Nat.le_refl _
      have h6 : st'.nr = s4.nr := by
        have := congrArg Prod.fst h; dsimp only at this; rw [← this]
        show (setVal cf d _ s4).nr = _
        unfold setVal; split <;> rfl
      omega

theorem Fresh.keep {fz : Bool} {a b : St V} (k : Keep a b) {s : Sig} (h : Fresh fz a s) : Fresh fz b s := by
  refine h.of k.nd k.ver k.der (fun o ho => ?_)
  cases o with
  | none => exact ho
  | some e =>
    unfold St.isDead at ho ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
    exact ⟨Nat.lt_of_lt_of_le ho.1 k.ne, k.dead e ho.1 ho.2⟩

theorem Fresh.ver {fz : Bool} {a b : St V} (k : Keep a b) {s : Sig} (h : Fresh fz a s) : b.curVer s = a.curVer s := by
  cases h with
  | src i => exact k.ver i
  | der d hd _ _ _ => exact (k.der d hd).2.1
  | frozen d hd _ _ _ => exact (k.der d hd).2.1

/-- When no function is called, IsDirty that does not return true has found every dependency up to date. -/
theorem check_still (n : Nat) : ∀ (c : Ctx) (st st' : St V) (o : Out V), InvE st → st.runs = [] → Still st st' →
    (∀ d, go cf n (.update c d) st = (st', .ok o) → Fresh true st' (.der d)) ∧
    (∀ ps : List Dp, go cf n (.check c ps) st = (st', .ok o) → o ≠ .dirty true →
      ∀ p, p ∈ ps → st'.curVer p.sig = p.ver ∧ Fresh true st' p.sig) := by
  induction n with
  | zero => intro c st st' o _ _ _; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ n ih =>
    intro c st st' o hi hr hs
    refine ⟨fun d h => ?_, fun ps h hne p hp => ?_⟩
    · change body cf (go cf n) (.update c d) st = _ at h
      unfold body at h; dsimp only at h
      split at h
      · rename_i hd
        split at h
        · exact (evalD_counts hi hd h).resolve_left (by have := hs.1; omega)
        · rename_i hv
          obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
          have k1 := go_ok h1 hi trivial
          have i1 := k1.inv hi
          split at h
          · have k2 := go_ok h i1 (Nat.lt_of_lt_of_le hd k1.steps.monoS.nd)
            obtain ⟨_, s2⟩ := hs.split k1.steps.monoS k2.steps.monoS
            exact (evalD_counts i1 (Nat.lt_of_lt_of_le hd k1.steps.monoS.nd) h).resolve_left (by have := s2.1; omega)
          · rename_i hne
            cases h
            have k := steps_keep k1.steps hr hs
            obtain ⟨e1, _, e3, _⟩ := k.der d hd
            have hf := (ih c st _ o1 hi hr hs).2 _ h1 (fun h => hne h)
            refine .der d (Nat.lt_of_lt_of_le hd k.nd) (by rw [e1]; cases hq : (st.ders d).val <;> simp_all) (fun p hp => ?_) (fun p hp => ?_)
            · exact (hf p (by rwa [e3] at hp)).1
            · exact (hf p (by rwa [e3] at hp)).2
      · cases h
    · cases ps with
      | nil => cases hp
      | cons q ps =>
        change body cf (go cf n) (.check c (q :: ps)) st = _ at h
        unfold body at h; dsimp only at h
        split at h
        · rename_i i hq
          split at h
          · rename_i hv
            rcases List.mem_cons.mp hp with rfl | hp
            · have k := steps_keep (go_ok h hi trivial).steps hr hs
              rw [hq]; exact ⟨(k.ver i).trans hv, .src i⟩
            · exact (ih c st st' o hi hr hs).2 ps h hne p hp
          · cases h; exact absurd rfl hne
        · rename_i j hq
          obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
          have k1 := go_ok h1 hi trivial
          have i1 := k1.inv hi
          have r1 := k1.shape.nil hr
          split at h
          · rename_i hv
            have k2 := go_ok h i1 trivial
            obtain ⟨t1, t2⟩ := hs.split k1.steps.monoS k2.steps.monoS
            have k := steps_keep k2.steps r1 t2
            have hf := (ih c st s1 o1 hi hr t1).1 j h1
            rcases List.mem_cons.mp hp with rfl | hp
            · rw [hq]; exact ⟨(hf.ver k).trans hv, hf.keep k⟩
            · exact (ih c s1 st' o i1 r1 t2).2 ps h hne p hp
          · cases h; exact absurd rfl hne

/-! ### The rounds of a flush -/

/-- Effect `e` needs no run, or the flush cannot run it: it is destroyed, it has not run yet, or every dependency has
  the recorded version and is up to date. -/
def Settled (st : St V) (e : Nat) : Prop :=
  (st.effs e).dead = true ∨ (st.effs e).pending = true ∨
    ∀ p, p ∈ (st.effs e).deps → st.curVer p.sig = p.ver ∧ Fresh true st p.sig

theorem Settled.keep {a b : St V} (k : Keep a b) {e : Nat} (he : e < a.ne) (h : Settled a e) : Settled b e := by
  rcases h with h | h | h
  · exact .inl (k.dead e he h)
  · rcases k.deps e he with h' | ⟨_, h'⟩
    · exact .inr (.inr (fun p hp => by rw [h'] at hp; cases hp))
    · exact .inr (.inl (h'.trans h))
  · refine .inr (.inr (fun p hp => ?_))
    rcases k.deps e he with h' | ⟨h', _⟩
    · rw [h'] at hp; cases hp
    · rw [h'] at hp; obtain ⟨h1, h2⟩ := h p hp
      exact ⟨(h2.ver k).trans h1, h2.keep k⟩

/-- The visit of an effect, when no function is called: it is settled. -/
theorem visit_settled {n : Nat} {e : Nat} {st s1 s2 : St V} {o1 o2 : Out V} (hi : InvE st) (hr : st.runs = []) (he : e < st.ne)
    (h1 : go cf n (.check .top (st.effs e).deps) st = (s1, .ok o1)) (h2 : runDirty (go cf n) e o1 s1 = (s2, .ok o2))
    (hs : Still st s2) : Ok cf 1 st s2 ∧ Settled s2 e := by
  have k1 := go_ok h1 hi trivial
  have i1 := k1.inv hi
  have r1 := k1.shape.nil hr
  unfold runDirty at h2
  split at h2
  · have k2 := go_ok h2 i1 r1
    have k2' : Ok cf 1 s1 s2 := k2
    refine ⟨(k1.mono (Nat.zero_le 1)).trans k2', ?_⟩
    obtain ⟨_, t2⟩ := hs.split k1.steps.monoS k2.steps.monoS
    rcases go_post h2 i1 r1 with ⟨r, h⟩ | h | h
    · have := start_counts k2.steps h; have := t2.1; omega
    · exact .inl h
    · unfold ready at h; dsimp only at h
      cases hd : (s2.effs e).dead with
      | true => exact .inl hd
      | false =>
        cases hp : (s2.effs e).pending with
        | true => exact .inr (.inl hp)
        | false =>
          rw [hd, hp] at h
          refine .inr (.inr (fun p hp => ?_))
          have : (s2.effs e).deps = [] := by simpa using h
          rw [this] at hp; cases hp
  · rename_i hne
    cases h2
    refine ⟨k1.mono (Nat.zero_le 1), .inr (.inr (fun p hp => ?_))⟩
    have k := steps_keep k1.steps hr hs
    rcases k.deps e he with h' | ⟨h', _⟩
    · rw [h'] at hp; cases hp
    · rw [h'] at hp
      exact (check_still n .top st s1 o1 hi hr hs).2 _ h1 (fun h => hne h) p hp

/-- RunUserEffects without a call of a function: every effect of the list is settled. -/
theorem users_still (n : Nat) : ∀ (es : List Nat) (st st' : St V) (o : Out V), InvE st → st.runs = [] → Still st st' →
    go cf n (.users es) st = (st', .ok o) → ∀ e, e ∈ es → e < st.ne → Settled st' e := by
  induction n with
  | zero => intro es st st' o _ _ _ h; cases h
  | succ n ih =>
    intro es st st' o hi hr hs h e he hlt
    cases es with
    | nil => cases he
    | cons x es =>
      change body cf (go cf n) (.users (x :: es)) st = _ at h
      unfold body at h; dsimp only at h
      -- the rest of the list, after `x` is settled in `s1`
      have R : ∀ s1, Ok cf 1 st s1 → (x < st.ne → Still st s1 → Settled s1 x) → go cf n (.users es) s1 = (st', .ok o) → Settled st' e := by
        intro s1 k1 hx h
        have i1 := k1.inv hi
        have r1 := k1.shape.nil hr
        have k2 := go_ok h i1 r1
        obtain ⟨t1, t2⟩ := hs.split k1.steps.monoS k2.steps.monoS
        rcases List.mem_cons.mp he with rfl | he
        · exact (hx hlt t1).keep (steps_keep k2.steps r1 t2) (Nat.lt_of_lt_of_le hlt k1.steps.monoS.ne)
        · exact ih es s1 st' o i1 r1 t2 h e he (Nat.lt_of_lt_of_le hlt k1.steps.monoS.ne)
      split at h
      · rename_i hd; exact R st (.refl st) (fun _ _ => .inl hd) h
      split at h
      · rename_i hp
        obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
        have k1 := (go_ok h1 hi trivial : Ok cf 0 st s1)
        exact R s1 (k1.mono (Nat.zero_le 1)) (fun hx t => (show Settled st x from .inr (.inl hp)).keep (steps_keep k1.steps hr t) hx) h
      · obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
        obtain ⟨o2, s2, h2, h⟩ := andThen_eq h
        have k1 := go_ok h1 hi trivial
        have k2 : Ok cf 1 s1 s2 := by
          unfold runDirty at h2; split at h2
          · exact go_ok h2 (k1.inv hi) (k1.shape.nil hr)
          · cases h2; exact .refl s1
        exact R s2 ((k1.mono (Nat.zero_le 1)).trans k2) (fun hx t => (visit_settled hi hr hx h1 h2 t).2) h

/-- What a primitive change of the traversal does to CollectedEffects and to the reached effects. -/
theorem mic_coll {a b : St V} (m : Mic cf lv a b) (hl : lv ≤ 2) : (∀ l, a.coll = some l → ∃ l', b.coll = some l' ∧ ∀ x, x ∈ l → x ∈ l') ∧
    (lv ≤ 1 → b.seen = a.seen) := by
  have S : b.coll = a.coll → b.seen = a.seen → (∀ l, a.coll = some l → ∃ l', b.coll = some l' ∧ ∀ x, x ∈ l → x ∈ l') ∧
      (lv ≤ 1 → b.seen = a.seen) := fun h1 h2 => ⟨fun l h => ⟨l, h1.trans h, fun _ h => h⟩, fun _ => h2⟩
  cases m with
  | newSrc tr v => unfold newSrc ownS at S ⊢; split at S <;> exact S rfl rfl
  | newDer tr fn ae => unfold newDer ownS at S ⊢; split at S <;> exact S rfl rfl
  | newEff kind fn c hv =>
    refine ⟨fun l h => ?_, fun _ => rfl⟩
    unfold newEff; dsimp only [St.emit]; split
    · rw [h]; exact ⟨_, rfl, fun x hx => List.mem_append_left _ hx⟩
    · exact ⟨l, h, fun _ h => h⟩
  | attach p x hx => unfold attach at S ⊢; split at S <;> exact S rfl rfl
  | track s => exact S (by unfold track; split <;> rfl) (by unfold track; split <;> rfl)
  | commitE x F rest hc hx hcn => exact S (by unfold commitE; split <;> rfl) (by unfold commitE; split <;> rfl)
  | setVal d r hd => exact S (by unfold setVal; split <;> rfl) (by unfold setVal; split <;> rfl)
  | addReact rx s => exact S (by unfold addReact; repeat' split
                                 all_goals rfl) (by unfold addReact; repeat' split
                                                    all_goals rfl)
  | markDead x ht hy _ => exact S (by unfold markDead; split <;> rfl) (by unfold markDead; split <;> rfl)
  | beginRound h => omega
  | endTrav h => omega
  | reach e h =>
    refine ⟨fun l hl => ?_, fun _ => by omega⟩
    unfold reach; dsimp only; split
    · rw [hl]; dsimp only; split
      · exact ⟨l, rfl, fun _ h => h⟩
      · exact ⟨_, rfl, fun x hx => List.mem_append_left _ hx⟩
    · exact ⟨l, hl, fun _ h => h⟩
  | _ => exact S rfl rfl

theorem steps_coll {a b : St V} (h : Steps cf lv a b) (hl : lv ≤ 2) : (∀ l, a.coll = some l → ∃ l', b.coll = some l' ∧ ∀ x, x ∈ l → x ∈ l') ∧
    (lv ≤ 1 → b.seen = a.seen) := by
  induction h with
  | refl => exact ⟨fun l h => ⟨l, h, fun _ h => h⟩, fun _ => rfl⟩
  | snoc h m ih =>
    obtain ⟨a1, a2⟩ := mic_coll m hl
    refine ⟨fun l h => ?_, fun h => (a2 h).trans (ih.2 h)⟩
    obtain ⟨l', h1, h2⟩ := ih.1 l h
    obtain ⟨l'', h3, h4⟩ := a1 l' h1
    exact ⟨l'', h3, fun x hx => h4 x (h2 x hx)⟩

/-- What the traversal has done with an effect that it reached: an effect of `$effect.pre` is settled, one of `$effect`
  is collected. -/
def Reached (st : St V) (e : Nat) : Prop :=
  (st.effs e).dead = true ∨ ((st.effs e).kind = .pre → Settled st e) ∧
    ((st.effs e).kind = .user → ∃ l, st.coll = some l ∧ e ∈ l)

theorem Reached.keep {a b : St V} (h : Steps cf lv a b) (hl : lv ≤ 2) (k : Keep a b) {e : Nat} (he : e < a.ne) (hr : Reached a e) :
    Reached b e := by
  rcases hr with h' | ⟨h1, h2⟩
  · exact .inl (k.dead e he h')
  · refine .inr ⟨fun hk => (h1 (by rw [← k.kind e he]; exact hk)).keep k he, fun hk => ?_⟩
    obtain ⟨l, e1, e2⟩ := h2 (by rw [← k.kind e he]; exact hk)
    obtain ⟨l', e3, e4⟩ := (steps_coll h hl).1 l e1
    exact ⟨l', e3, e4 e e2⟩

/-- TraverseEffectTree without a call of a function. -/
theorem trav_still (n : Nat) : ∀ (es : List Nat) (st st' : St V) (o : Out V), InvE st → KidsOk st → st.runs = [] → Still st st' →
    (∃ l, st.coll = some l) → (∀ e, e ∈ es → e < st.ne) → (∀ e, e ∈ st.seen → e < st.ne ∧ Reached st e) →
    go cf n (.trav es) st = (st', .ok o) →
    (∀ e, e ∈ es → Reached st' e) ∧ (∀ e, e ∈ st'.seen → e < st'.ne ∧ Reached st' e) := by
  induction n with
  | zero => intro es st st' o _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro es st st' o hi hK hr hs hc hes hJ h
    cases es with
    | nil => cases h; exact ⟨fun _ h => by (cases h), hJ⟩
    | cons e es =>
      have hle := hes e List.mem_cons_self
      -- the rest, once `e` has been reached in `s`
      have R : ∀ s es', Steps cf 2 st s → s.runs = [] → (∀ e, e ∈ es' → e < s.ne) → (∀ x, x ∈ es → x ∈ es') →
          (Still st s → Reached s e ∧ ∀ x, x ∈ s.seen → x < s.ne ∧ Reached s x) →
          go cf n (.trav es') s = (st', .ok o) → (∀ e', e' ∈ e :: es → Reached st' e') ∧ (∀ e, e ∈ st'.seen → e < st'.ne ∧ Reached st' e) := by
        intro s es' k hrs hb hsub hx h
        have i1 := k.inv hi
        have k2 := (go_ok h i1 hrs).steps
        have k2 : Steps cf 2 s st' := k2
        obtain ⟨t1, t2⟩ := hs.split k.monoS k2.monoS
        obtain ⟨x1, x2⟩ := hx t1
        have hc1 : ∃ l, s.coll = some l := by
          obtain ⟨l, hl⟩ := hc; obtain ⟨l', hl', _⟩ := (steps_coll k (Nat.le_refl 2)).1 l hl; exact ⟨l', hl'⟩
        obtain ⟨y1, y2⟩ := ih es' s st' o i1 (k.keep (fun _ _ => mic_kids) hK) hrs t2 hc1 hb x2 h
        refine ⟨fun x hx => ?_, y2⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact x1.keep k2 (Nat.le_refl 2) (steps_keep k2 hrs t2) (Nat.lt_of_lt_of_le hle k.monoS.ne)
        · exact y1 x (hsub x hx)
      change body cf (go cf n) (.trav (e :: es)) st = _ at h
      unfold body at h; dsimp only at h
      split at h
      · rename_i hd
        refine R st es .refl hr (fun x hx => hes x (List.mem_cons_of_mem _ hx)) (fun _ h => h) (fun _ => ⟨?_, hJ⟩) h
        cases hdd : (st.effs e).dead with
        | true => exact .inl hdd
        | false => rw [hdd] at hd; exact (hJ e (by simpa using hd)).2
      have m0 : Mic cf 2 st (reach e st) := .reach e (Nat.le_refl 2)
      have k0 := m0.one
      have i0 := k0.inv hi
      have r0 : (reach e st).runs = [] := hr
      have K0 := steps_keep k0 hr (show Still st (reach e st) from ⟨rfl, rfl⟩)
      have hkids := k0.keep (fun _ _ => mic_kids) hK
      have hold : ∀ x, x ∈ st.seen → x < (reach e st).ne ∧ Reached (reach e st) x := fun x hx =>
        ⟨(hJ x hx).1, (hJ x hx).2.keep k0 (Nat.le_refl 2) K0 (hJ x hx).1⟩
      have hseen : (reach e st).seen = e :: st.seen := rfl
      have hcoll : (st.effs e).kind = .user → ∃ l, (reach e st).coll = some l ∧ e ∈ l := by
        intro hk; obtain ⟨l, hl⟩ := hc
        unfold reach; dsimp only; rw [ite_eq_left hk, hl]; dsimp only
        split
        · rename_i hm; exact ⟨l, rfl, by simpa using hm⟩
        · exact ⟨_, rfl, by simp⟩
      split at h
      · rename_i hk
        obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
        obtain ⟨o2, s2, h2, h⟩ := andThen_eq h
        have k1 := go_ok h1 i0 trivial
        have k2 : Ok cf 1 s1 s2 := by
          unfold runDirty at h2; split at h2
          · exact go_ok h2 (k1.inv i0) (k1.shape.nil r0)
          · cases h2; exact .refl s1
        have k12 : Ok cf 1 (reach e st) s2 := (k1.mono (Nat.zero_le 1)).trans k2
        have k := k0.trans (k12.steps.mono (Nat.le_succ 1))
        have M := k.monoS
        refine R s2 _ k (k12.shape.nil r0) (fun x hx => ?_) (fun x hx => List.mem_append_right _ hx) (fun t => ?_) h
        · rcases List.mem_append.mp hx with hx | hx
          · exact k.keep (fun _ _ => mic_kids) hK e x hx
          · exact Nat.lt_of_lt_of_le (hes x (List.mem_cons_of_mem _ hx)) M.ne
        · have t1 := (t.split k0.monoS k12.steps.monoS).2
          have K1 := steps_keep k12.steps r0 t1
          have hse := (visit_settled i0 r0 hle h1 h2 t1).2
          have hke : (s2.effs e).kind = .pre := by rw [K1.kind e hle]; exact hk
          have hr1 : Reached s2 e := .inr ⟨fun _ => hse, fun h => by rw [hke] at h; cases h⟩
          refine ⟨hr1, fun x hx => ?_⟩
          rw [(steps_coll k12.steps (Nat.le_succ 1)).2 (Nat.le_refl 1), hseen] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨Nat.lt_of_lt_of_le hle M.ne, hr1⟩
          · exact ⟨Nat.lt_of_lt_of_le (hJ x hx).1 M.ne, (hold x hx).2.keep k12.steps (Nat.le_succ 1) K1 (hold x hx).1⟩
      · rename_i hk
        have hr1 : Reached (reach e st) e := .inr ⟨fun h => absurd h hk, fun h => hcoll h⟩
        refine R (reach e st) _ k0 r0 (fun x hx => ?_) (fun x hx => List.mem_append_right _ hx) (fun _ => ⟨hr1, fun x hx => ?_⟩) h
        · rcases List.mem_append.mp hx with hx | hx
          · exact hkids e x hx
          · exact hes x (List.mem_cons_of_mem _ hx)
        · rw [hseen] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hle, hr1⟩
          · exact hold x hx

/-- A round without a call of a function: every effect other than a root is settled. -/
theorem round_still {n : Nat} {st st' : St V} {o : Out V} (hi : InvE st) (hK : KidsOk st) (hr : st.runs = []) (hs : Still st st')
    (h : go cf n .round st = (st', .ok o)) {e : Nat} (he : e < st.ne) (hk : (st.effs e).kind ≠ .root) : Settled st' e := by
  cases n with
  | zero => cases h
  | succ n =>
    change body cf (go cf n) .round st = _ at h
    unfold body at h; dsimp only at h
    obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
    obtain ⟨o2, s2, h2, h⟩ := andThen_eq h
    have k0 : Steps cf 3 st (beginRound st) := (Mic.beginRound (Nat.le_refl 3)).one
    have i0 := k0.inv hi
    have K0 := k0.keep (fun _ _ => mic_kids) hK
    have k1 := go_ok h1 i0 hr
    have k1s : Steps cf 2 (beginRound st) s1 := k1.steps
    have i1 := k1.inv i0
    have r1 := k1.shape.nil (show (beginRound st).runs = [] from hr)
    have k2 := go_ok h2 i1 r1
    have k2s : Steps cf 2 s1 s2 := k2.steps
    have r2 := k2.shape.nil r1
    have k3 : Steps cf 3 s2 (endTrav s2) := (Mic.endTrav (Nat.le_refl 3)).one
    have i3 := k3.inv (k2.inv i1)
    have k4 := go_ok h i3 r2
    have k4s : Steps cf 1 (endTrav s2) st' := k4.steps
    have t0 := (hs.split k0.monoS (k1s.monoS.trans (k2s.monoS.trans (k3.monoS.trans k4s.monoS)))).2
    obtain ⟨t1, t0⟩ := t0.split k1s.monoS (k2s.monoS.trans (k3.monoS.trans k4s.monoS))
    obtain ⟨t2, t0⟩ := t0.split k2s.monoS (k3.monoS.trans k4s.monoS)
    have t3 := (t0.split k3.monoS k4s.monoS).2
    have hroots : ∀ e, e ∈ st.roots → e < (beginRound st).ne := by
      intro e he; unfold St.roots St.all at he; exact List.mem_range.mp (List.mem_filter.mp he).1
    obtain ⟨_, j1⟩ := trav_still n _ (beginRound st) s1 o1 i0 K0 hr t1 ⟨[], rfl⟩ hroots (fun e he => by cases he) h1
    have hc1 : ∃ l, s1.coll = some l := by
      obtain ⟨l, h, _⟩ := (steps_coll k1s (Nat.le_refl 2)).1 [] rfl; exact ⟨l, h⟩
    obtain ⟨j2, _⟩ := trav_still n _ s1 s2 o2 i1 (k1s.keep (fun _ _ => mic_kids) K0) r1 t2 hc1
      (fun e he => List.mem_range.mp he) j1 h2
    have M1 := k1s.monoS
    have M2 := k2s.monoS
    have he1 : e < s1.ne := Nat.lt_of_lt_of_le he M1.ne
    have he2 : e < s2.ne := Nat.lt_of_lt_of_le he1 M2.ne
    have Kf := steps_keep k4s r2 t3
    have he3 : e < (endTrav s2).ne := he2
    have hkind : (s2.effs e).kind = (st.effs e).kind := (M2.kind e he1).trans (M1.kind e he)
    rcases j2 e (List.mem_range.mpr he1) with h' | ⟨h', h''⟩
    · exact .inl (Kf.dead e he3 h')
    · cases hq : (st.effs e).kind with
      | root => exact absurd hq hk
      | pre =>
        have hse := h' (hkind.trans hq)
        have hse' : Settled (endTrav s2) e := hse.keep (steps_keep k3 r2 ⟨rfl, rfl⟩) he2
        exact hse'.keep Kf he3
      | user =>
        obtain ⟨l, hl, hm⟩ := h'' (hkind.trans hq)
        rw [hl] at h
        exact users_still n _ _ st' o i3 r2 t3 h e hm he3

/-- **A flush that ends normally ends with a round in which nothing happened**, so that every effect that existed at its
  start (`s`), other than a root, is settled. -/
theorem flush_settled (n : Nat) : ∀ (st st' : St V) (o : Out V), InvE st → KidsOk st → st.runs = [] →
    go cf n .flush st = (st', .ok o) → ∀ e, e < st.ne → (st.effs e).kind ≠ .root → Settled st' e := by
  induction n with
  | zero => intro st st' o _ _ _ h; cases h
  | succ n ih =>
    intro st st' o hi hK hr h e he hk
    change body cf (go cf n) .flush st = _ at h
    unfold body at h; dsimp only at h
    obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
    have k1 := go_ok h1 hi hr
    split at h
    · rename_i hs; cases h; exact round_still hi hK hr hs h1 he hk
    · exact ih s1 st' o (k1.inv hi) (k1.steps.keep (fun _ _ => mic_kids) hK) (k1.shape.nil hr) h e
        (Nat.lt_of_lt_of_le he k1.steps.monoS.ne) (by rw [k1.steps.monoS.kind e he]; exact hk)

/-! ### Versions grow -/

theorem mic_sver {a b : St V} (m : Mic cf lv a b) (hi : InvV a) (i : Nat) : a.sver i ≤ b.sver i := by
  cases m with
  | setSrc j v =>
    show a.sver i ≤ fset a.sver j (a.wv + 1) i
    by_cases h : i = j
    · subst h; rw [fset_same]; exact Nat.le_succ_of_le (hi.src i)
    · rw [fset_ne _ _ h]; exact Nat.le_refl _
  | newSrc tr v => unfold newSrc ownS; split <;> exact Nat.le_refl _
  | newDer tr fn ae => unfold newDer ownS; split <;> exact Nat.le_refl _
  | attach p x hx => unfold attach; split <;> exact Nat.le_refl _
  | track s => unfold track; split <;> exact Nat.le_refl _
  | commitE x F rest hc hx hcn => unfold commitE; split <;> exact Nat.le_refl _
  | setVal d r hd => unfold setVal; split <;> exact Nat.le_refl _
  | addReact rx s => unfold addReact; repeat' split
                     all_goals exact Nat.le_refl _
  | markDead x ht hy _ => unfold markDead; split <;> exact Nat.le_refl _
  | _ => exact Nat.le_refl _

theorem steps_sver {a b : St V} (h : Steps cf lv a b) (hi : Inv a) (i : Nat) : a.sver i ≤ b.sver i := by
  induction h with
  | refl => exact Nat.le_refl _
  | snoc h m ih => exact Nat.le_trans ih (mic_sver m (h.invAll hi).v i)

/-- A write that changes the value of source `i` gives it a version greater than every recorded one. -/
theorem write_newer {st : St V} (hi : Inv st) (i : Nat) (v : V) {e : Nat} {p : Dp} (hp : p ∈ (st.effs e).deps) :
    p ∈ ((setSrc i v st).effs e).deps ∧ p.ver < (setSrc i v st).sver i := by
  refine ⟨hp, ?_⟩
  have := hi.v.dep e p hp
  show p.ver < fset st.sver i (st.wv + 1) i
  rw [fset_same]; omega

/-! ### A change runs the effect -/

/-- **A flush runs every effect with a dependency that is not up to date.** Effect `e` has run, with the dependencies
  `D` (`T`: it returned a teardown function). After any history of code and flushes (from `a` to `b`), and a flush
  that ends normally, one of these holds:
  * the function of `e` was called again;
  * DestroyEffect was performed on `e`;
  * `T`, and `e` was suspended: its teardown function was called;
  * every dependency has the version that the run recorded, and is up to date.
  Nothing is assumed about the derived that owns `e`: it may be disconnected
  (effect.owned-derived.disconnect.no-teardown) or connected (effect.owned-derived.reconnect). -/
theorem settled_or_runs {a b st' : St V} (h : Steps cf lv a b) (hi : Inv a) (hK : KidsOk a) (hr : b.runs = []) {n : Nat} {o : Out V}
    (hf : go cf n .flush b = (st', .ok o)) {e : Nat} (he : e < a.ne) (hk : (a.effs e).kind ≠ .root) {D : List Dp} {T : Bool}
    (hc : Core a e D T) :
    (∃ r, New a st' (.start e r)) ∨ Ev.destroying e ∈ st'.log ∨
    (T = true ∧ (st'.effs e).susp = true ∧ ((a.effs e).susp = true ∨ New a st' (.td e))) ∨
    ∀ p, p ∈ D → st'.curVer p.sig = p.ver ∧ Fresh true st' p.sig := by
  have ib := h.invAll hi
  have M := h.monoS
  have k2 := go_ok hf ib.e hr
  have k2s : Steps cf 3 b st' := k2.steps
  have hall : Steps cf (max lv 3) a st' := (h.mono (Nat.le_max_left _ _)).trans (k2s.mono (Nat.le_max_right _ _))
  rcases kept hall he hc with h' | h' | ⟨⟨h1, h2, _, h4⟩, h5⟩
  · exact .inl h'
  · exact .inr (.inl h')
  · rcases h4 with ⟨_, h4, _⟩ | ⟨h4, _, _, h6⟩
    · have hs := flush_settled n b st' o ib.e (h.keep (fun _ _ => mic_kids) hK) hr hf e (Nat.lt_of_lt_of_le he M.ne)
        (by rw [M.kind e he]; exact hk)
      rcases hs with hs | hs | hs
      · rw [h1] at hs; cases hs
      · rw [h2] at hs; cases hs
      · exact .inr (.inr (.inr (by rw [← h4]; exact hs)))
    · exact .inr (.inr (.inl ⟨h6, h4, h5 h4⟩))

/-- **effect.owned-derived.disconnect.no-teardown and effect.owned-derived.reconnect: a change of a source that the last
  run of `e` read runs `e` again in the next flush**, whether or not the derived that owns `e` is connected: after
  any history in which source `i` got a version greater than the recorded one (`write_newer`: every write that
  changes its value), a flush that ends normally calls the function of `e`, unless DestroyEffect is performed on `e`
  or, only if the run returned a teardown function, `e` is suspended (that function is called). -/
theorem change_runs {a b st' : St V} (h : Steps cf lv a b) (hi : Inv a) (hK : KidsOk a) (hr : b.runs = []) {n : Nat} {o : Out V}
    (hf : go cf n .flush b = (st', .ok o)) {e : Nat} (he : e < a.ne) (hk : (a.effs e).kind ≠ .root) {T : Bool}
    (hc : Core a e (a.effs e).deps T) {i v : Nat} (hp : ⟨.src i, v⟩ ∈ (a.effs e).deps) (hv : v < b.sver i) :
    (∃ r, New a st' (.start e r)) ∨ Ev.destroying e ∈ st'.log ∨
    (T = true ∧ (st'.effs e).susp = true ∧ ((a.effs e).susp = true ∨ New a st' (.td e))) := by
  rcases settled_or_runs h hi hK hr hf he hk hc with h' | h' | h' | h'
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr h')
  · have ib := h.invAll hi
    have := steps_sver (go_ok hf ib.e hr).steps ib i
    have h2 : st'.sver i = v := (h' _ hp).1
    omega

/-- **effect.owned-derived.disconnect.no-teardown for a history**: between two operations, derived `d` is disconnected and
  owns `e`, which has run and has no teardown function. An event handler assigns another value to a source that the
  run read; the next flush, if it ends normally, calls the function of `e`, unless DestroyEffect is performed on
  it. -/
theorem no_teardown_runs {st st' : St V} (h : Rest st) (hK : KidsOk st) {e d : Nat} (_hd : (st.ders d).conn = false) (ho : e ∈ (st.ders d).owned)
    (hl : (st.effs e).dead = false) (hp : (st.effs e).pending = false) (hs : (st.effs e).susp = false) (ht : (st.effs e).td = none)
    {i v : Nat} (hdep : ⟨.src i, v⟩ ∈ (st.effs e).deps) (u : Bool) (w : V) (hw : cf.eqv w (st.sval i) = false) {n m : Nat} {o : Out V}
    (hf : go cf m .flush (step cf (n + 2) (.handler (.write u i w (fun _ => .ret w))) st) = (st', .ok o)) :
    (∃ r, New st st' (.start e r)) ∨ Ev.destroying e ∈ st'.log := by
  have hr := step_steps (cf := cf) h (n + 2) (.handler (.write u i w (fun _ => .ret w)))
  have hstep : step cf (n + 2) (.handler (.write u i w (fun _ => .ret w))) st = (setSrc i w st).emit (.out none) := by
    unfold step; dsimp only
    rw [write_ok (c := .top) (show checkMutation .top u (.src i) st = none from rfl), hw]
    rfl
  have hown := h.inv.e.ownR d e ho
  have hrun : e ∉ running st := by unfold running; rw [h.runs]; exact List.not_mem_nil
  have := change_runs hr.1 h.inv hK (hr.2.nil h.runs) hf hown.2.2 hown.1 (T := false)
    ⟨hl, hp, hrun, .inl ⟨hs, rfl, .inl ht⟩⟩ hdep (by rw [hstep]; exact (write_newer h.inv i w hdep).2)
  rcases this with h | h | ⟨h, _⟩
  · exact .inl h
  · exact .inr h
  · cases h

/-- **effect.owned-derived.reconnect, the later changes**: RunEffect(e), when the derived is connected again (`w` is
  `resume`) or for any other reason, completes normally and calls the function. After any later history, if a source
  that this run recorded (event `track r (src i)` when the function had returned, state `s`) has got another version,
  a flush that ends normally calls the function again (first its teardown function: `Alternate`), unless DestroyEffect
  was performed on `e`, or `e` was suspended again. -/
theorem tracked_change_runs {n m : Nat} {c : Ctx} {e : Nat} {w : Why} {st a b st' : St V} {o o' : Out V} (hi : Inv st) (hK : KidsOk st)
    (hr : e ∉ running st) (he : e < st.ne) (hk : (st.effs e).kind ≠ .root)
    (hp : Pre (.runE c e w : Task V) st) (h : go cf (n + 1) (.runE c e w) st = (a, .ok o))
    (hb : Steps cf lv a b) (hbr : b.runs = []) (hf : go cf m .flush b = (st', .ok o')) :
    (a.effs e).dead = true ∨ ready w (a.effs e) = false ∨ Ev.destroying e ∈ st'.log ∨ ∃ s r, New st s (.start e r) ∧ Mono s a ∧
      ∀ i, Ev.track r (.src i) ∈ s.log → (∀ v, ⟨.src i, v⟩ ∈ (a.effs e).deps → v < b.sver i) →
        (∃ r', New a st' (.start e r')) ∨ Ev.destroying e ∈ st'.log ∨ ((st'.effs e).susp = true ∧ New a st' (.td e)) := by
  have ka := go_ok h hi.e hp
  have ia := ka.steps.invAll hi
  have hne := Nat.lt_of_lt_of_le he ka.steps.monoS.ne
  have ib := hb.invAll ia
  have kf := (go_ok hf ib.e hbr).steps
  rcases run_tracks hi hp h with h1 | h1 | ⟨s, r, h1, h2, h3⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  rcases h3 with h3 | ⟨h3, h4, h5⟩
  · exact .inr (.inr (.inl (kf.monoS.mem (hb.monoS.mem h3))))
  cases hd : (a.effs e).dead with
  | true => exact .inl rfl
  | false =>
    refine .inr (.inr (.inr ⟨s, r, h1, h2, fun i ht hv => ?_⟩))
    obtain ⟨p, hpm, hps⟩ := List.mem_map.mp ((h5 (.src i)).mp ht)
    obtain ⟨ps, pv⟩ := p
    dsimp only at hps; subst hps
    have hrun : e ∉ running a := by rw [ka.shape.running]; exact hr
    have := change_runs hb ia (ka.steps.keep (fun _ _ => mic_kids) hK) hbr hf hne (by rw [ka.steps.monoS.kind e he]; exact hk) (T := true)
      ⟨hd, h3, hrun, .inl ⟨h4, rfl, .inr rfl⟩⟩ hpm (hv pv hpm)
    rcases this with h | h | ⟨_, h6, h7⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h6, h7.resolve_left (by rw [h4]; decide)⟩)

/-- The invariant and the bound on children, for every history. -/
theorem steps_kids (cf : Cfg V) (n : Nat) (ops : List (Op V)) : KidsOk (steps cf n ops (init cf)) :=
  (steps_ok (cf := cf) n ops _ (init_rest cf)).1.keep (fun _ _ => mic_kids) (fun p k h => by cases h)

end SvelteReactivity.Pkg05DerivedEffects04
