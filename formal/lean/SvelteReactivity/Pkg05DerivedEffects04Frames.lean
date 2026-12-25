/-
  Annex D.1, package 05-derived-effects-04: the invariants of the run records (`InvF`: what a run has read and
  created, sec-adddependency, sec-reactivity-owned-sources) and of the versions (`InvV`, sec-reactivity-versions).

  Clause references: those of `Pkg05DerivedEffects04Machine.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04Go

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {lv : Nat}

/-- The run records agree with the log: the reads of a run in progress are those that the log has for its number, and
  it owns every signal that the log says that it created. -/
structure InvF (st : St V) : Prop where
  ids : ∀ F, F ∈ st.runs → F.id < st.nr
  nodup : (st.runs.map (·.id)).Nodup
  evT : ∀ r s, Ev.track r s ∈ st.log → r < st.nr
  evO : ∀ r s, Ev.own r s ∈ st.log → r < st.nr
  trk : ∀ F, F ∈ st.runs → ∀ s, Ev.track F.id s ∈ st.log ↔ s ∈ F.acc.map (·.1)
  own : ∀ F, F ∈ st.runs → ∀ s, Ev.own F.id s ∈ st.log → s ∈ F.own

/-- No version is greater than WriteVersion: those of the signals, those that the runs in progress have seen, and
  those that the effects have recorded. -/
structure InvV (st : St V) : Prop where
  src : ∀ i, st.sver i ≤ st.wv
  der : ∀ d, (st.ders d).ver ≤ st.wv
  fresh : ∀ d, st.nd ≤ d → (st.ders d).ver = 0
  acc : ∀ F, F ∈ st.runs → ∀ p, p ∈ F.acc → ∀ v, p.2 = some v → v ≤ st.wv
  dep : ∀ e p, p ∈ (st.effs e).deps → p.ver ≤ st.wv

theorem mem_note (acc : Acc) (s x : Sig) : x ∈ (note acc s).map (·.1) ↔ x ∈ acc.map (·.1) ∨ x = s := by
  unfold note; split
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨.inl, fun h => h.elim id (fun h => h ▸ List.mem_map_of_mem hp)⟩
  · simp

theorem stamp_fst (acc : Acc) (s : Sig) (v : Option Nat) : (stamp acc s v).map (·.1) = acc.map (·.1) := by
  unfold stamp; rw [List.map_map]
  exact List.map_congr_left (fun p _ => by simp only [Function.comp]; split <;> rfl)

/-- An event that is neither a recorded read nor a creation of a signal. -/
def other : Ev V → Prop
  | .track _ _ | .own _ _ => False
  | _ => True

theorem InvF.of {st st' : St V} (h : InvF st) (hr : st'.runs = st.runs) (hn : st'.nr = st.nr)
    (hl : ∃ l, st'.log = st.log ++ l ∧ ∀ x, x ∈ l → other x) : InvF st' := by
  obtain ⟨l, hl, ho⟩ := hl
  have T : ∀ r s, Ev.track r s ∈ st'.log ↔ Ev.track r s ∈ st.log := by
    intro r s; rw [hl, List.mem_append]; exact ⟨fun h => h.elim id (fun h => (ho _ h).elim), .inl⟩
  have O : ∀ r s, Ev.own r s ∈ st'.log ↔ Ev.own r s ∈ st.log := by
    intro r s; rw [hl, List.mem_append]; exact ⟨fun h => h.elim id (fun h => (ho _ h).elim), .inl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, hn]; exact h1
  · rw [hr]; exact h2
  · intro r s; rw [T, hn]; exact h3 r s
  · intro r s; rw [O, hn]; exact h4 r s
  · rw [hr]; intro F hF s; rw [T]; exact h5 F hF s
  · rw [hr]; intro F hF s; rw [O]; exact h6 F hF s

theorem InvF.ownS {st : St V} (h : InvF st) (tr : Bool) (s : Sig) : InvF (ownS tr s st) := by
  unfold Pkg05DerivedEffects04.ownS; split
  · rename_i F rest hr
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [hr] at h1 h2 h5 h6
    have hF : F.id ∉ rest.map (·.id) := (List.nodup_cons.mp h2).1
    refine ⟨?_, by exact h2, ?_, ?_, ?_, ?_⟩ <;> dsimp only [St.emit]
    · intro G hG; rcases List.mem_cons.mp hG with rfl | hG
      · exact h1 F List.mem_cons_self
      · exact h1 G (List.mem_cons_of_mem _ hG)
    · intro r x hm; exact h3 r x (by simpa using hm)
    · intro r x hm; simp only [List.mem_append, List.mem_singleton, Ev.own.injEq] at hm
      rcases hm with hm | ⟨rfl, _⟩
      · exact h4 r x hm
      · exact h1 F List.mem_cons_self
    · intro G hG x; rcases List.mem_cons.mp hG with rfl | hG
      · simpa using h5 F List.mem_cons_self x
      · simpa using h5 G (List.mem_cons_of_mem _ hG) x
    · intro G hG x hm; simp only [List.mem_append, List.mem_singleton, Ev.own.injEq] at hm
      rcases List.mem_cons.mp hG with rfl | hG
      · rcases hm with hm | ⟨_, rfl⟩
        · exact List.mem_cons_of_mem _ (h6 F List.mem_cons_self x hm)
        · exact List.mem_cons_self
      · rcases hm with hm | ⟨hid, _⟩
        · exact h6 G (List.mem_cons_of_mem _ hG) x hm
        · exact absurd (hid ▸ List.mem_map_of_mem hG) hF
  · exact h

theorem InvF.push {st st' : St V} (h : InvF st) (rx : Rx) (hr : st'.runs = { id := st.nr, rx := rx } :: st.runs)
    (hn : st'.nr = st.nr + 1) (hl : ∃ x, st'.log = st.log ++ [x] ∧ other x) : InvF st' := by
  obtain ⟨x, hl, ho⟩ := hl
  have T : ∀ r s, Ev.track r s ∈ st'.log ↔ Ev.track r s ∈ st.log := by
    intro r s; rw [hl, List.mem_append]
    exact ⟨fun h => h.elim id (fun h => by rw [← List.mem_singleton.mp h] at ho; exact ho.elim), .inl⟩
  have O : ∀ r s, Ev.own r s ∈ st'.log ↔ Ev.own r s ∈ st.log := by
    intro r s; rw [hl, List.mem_append]
    exact ⟨fun h => h.elim id (fun h => by rw [← List.mem_singleton.mp h] at ho; exact ho.elim), .inl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, hn]; intro F hF; rcases List.mem_cons.mp hF with rfl | hF
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h1 F hF)
  · rw [hr]; refine List.nodup_cons.mpr ⟨fun hm => ?_, h2⟩
    obtain ⟨F, hF, he⟩ := List.mem_map.mp hm
    have := h1 F hF; simp only at he; omega
  · intro r s; rw [T, hn]; exact fun h => Nat.lt_succ_of_lt (h3 r s h)
  · intro r s; rw [O, hn]; exact fun h => Nat.lt_succ_of_lt (h4 r s h)
  · rw [hr]; intro F hF s; rw [T]; rcases List.mem_cons.mp hF with rfl | hF
    · exact ⟨fun h => absurd (h3 _ s h) (Nat.lt_irrefl _), fun h => by cases h⟩
    · exact h5 F hF s
  · rw [hr]; intro F hF s; rw [O]; rcases List.mem_cons.mp hF with rfl | hF
    · exact fun h => absurd (h4 _ s h) (Nat.lt_irrefl _)
    · exact h6 F hF s

theorem InvF.popRun {st st' : St V} (h : InvF st) (hr : st'.runs = st.runs.tail) (hn : st'.nr = st.nr)
    (hl : ∃ l, st'.log = st.log ++ l ∧ ∀ x, x ∈ l → other x) : InvF st' := by
  refine InvF.of (st := { st with runs := st.runs.tail }) ?_ hr hn hl
  have hs := List.tail_sublist st.runs
  exact ⟨fun F hF => h.ids F (hs.subset hF), h.nodup.sublist (hs.map _), h.evT, h.evO,
    fun F hF => h.trk F (hs.subset hF), fun F hF => h.own F (hs.subset hF)⟩

theorem mic_invF {st st' : St V} (m : Mic cf lv st st') (h : InvF st) : InvF st' := by
  have L0 : ∃ l, st.log = st.log ++ l ∧ ∀ x, x ∈ l → other x := ⟨[], by simp, fun _ h => by cases h⟩
  have L1 : ∀ a : Ev V, other a → ∃ l, st.log ++ [a] = st.log ++ l ∧ ∀ x, x ∈ l → other x :=
    fun a ha => ⟨[a], rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact ha⟩
  cases m with
  | note e hp => exact h.of rfl rfl (L1 e (by cases e <;> simp_all [plain, other]))
  | setSrc i v => exact h.of rfl rfl (L1 _ trivial)
  | newSrc tr v => exact InvF.ownS (h.of (st' := { st with sval := fset st.sval st.ns v, ns := st.ns + 1 }) rfl rfl L0) _ _
  | newDer tr fn ae =>
    exact InvF.ownS (h.of (st' := { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 }) rfl rfl L0) _ _
  | newEff kind fn c _ => exact h.of rfl rfl (L1 _ trivial)
  | attach p e _ => unfold attach; split <;> exact h.of rfl rfl L0
  | track s =>
    unfold track; split
    · exact h
    · rename_i F rest hr
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      rw [hr] at h1 h2 h5 h6
      have hF : F.id ∉ rest.map (·.id) := (List.nodup_cons.mp h2).1
      refine ⟨?_, by exact h2, ?_, ?_, ?_, ?_⟩ <;> dsimp only [St.emit]
      · intro G hG; rcases List.mem_cons.mp hG with rfl | hG
        · exact h1 F List.mem_cons_self
        · exact h1 G (List.mem_cons_of_mem _ hG)
      · intro r x hm; simp only [List.mem_append, List.mem_singleton, Ev.track.injEq] at hm
        rcases hm with hm | ⟨rfl, _⟩
        · exact h3 r x hm
        · exact h1 F List.mem_cons_self
      · intro r x hm; exact h4 r x (by simpa using hm)
      · intro G hG x; simp only [List.mem_append, List.mem_singleton, Ev.track.injEq]
        rcases List.mem_cons.mp hG with rfl | hG
        · rw [mem_note]; simp [h5 F List.mem_cons_self x]
        · rw [← h5 G (List.mem_cons_of_mem _ hG) x]
          exact ⟨fun hm => hm.elim id (fun hm => absurd (hm.1 ▸ List.mem_map_of_mem hG) hF), .inl⟩
      · intro G hG x hm; rcases List.mem_cons.mp hG with rfl | hG
        · exact h6 F List.mem_cons_self x (by simpa using hm)
        · exact h6 G (List.mem_cons_of_mem _ hG) x (by simpa using hm)
  | stamp s =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hr : (stampS s (st.curVer s) st).runs = onTop (fun F => { F with acc := stamp F.acc s (some (st.curVer s)) }) st.runs := rfl
    cases hc : st.runs with
    | nil => rw [hc] at hr; refine ⟨?_, ?_, h3, h4, ?_, ?_⟩ <;> rw [hr] <;> simp [onTop]
    | cons F rest =>
      rw [hc] at hr h1 h2 h5 h6; simp only [onTop] at hr
      refine ⟨?_, ?_, h3, h4, ?_, ?_⟩ <;> rw [hr]
      · intro G hG; rcases List.mem_cons.mp hG with rfl | hG
        · exact h1 F List.mem_cons_self
        · exact h1 G (List.mem_cons_of_mem _ hG)
      · exact h2
      · intro G hG x; rcases List.mem_cons.mp hG with rfl | hG
        · rw [stamp_fst]; exact h5 F List.mem_cons_self x
        · exact h5 G (List.mem_cons_of_mem _ hG) x
      · intro G hG x; rcases List.mem_cons.mp hG with rfl | hG
        · exact h6 F List.mem_cons_self x
        · exact h6 G (List.mem_cons_of_mem _ hG) x
  | beginD d _ => exact h.push _ rfl rfl ⟨_, rfl, trivial⟩
  | beginE e _ _ _ => exact h.push _ rfl rfl ⟨_, rfl, trivial⟩
  | commitE e F rest hr _ _ =>
    unfold commitE; split
    · exact h
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      rw [hr] at h1 h2 h5 h6
      have hr' : ∀ r, ({ st with runs := onTop (fun F => { F with done := true }) st.runs }.setE e r).runs =
          { F with done := true } :: rest := fun _ => by simp [St.setE, hr, onTop]
      refine ⟨?_, ?_, h3, h4, ?_, ?_⟩ <;> rw [hr']
      · intro G hG; rcases List.mem_cons.mp hG with rfl | hG
        · exact h1 F List.mem_cons_self
        · exact h1 G (List.mem_cons_of_mem _ hG)
      · exact h2
      · intro G hG; rcases List.mem_cons.mp hG with rfl | hG
        · exact h5 F List.mem_cons_self
        · exact h5 G (List.mem_cons_of_mem _ hG)
      · intro G hG; rcases List.mem_cons.mp hG with rfl | hG
        · exact h6 F List.mem_cons_self
        · exact h6 G (List.mem_cons_of_mem _ hG)
  | commitD d F rest _ _ => exact h.of rfl rfl L0
  | popRun => exact h.popRun rfl rfl L0
  | setVal d r hdn => unfold setVal; split <;> exact h.of rfl rfl L0
  | addReact rx s => unfold addReact; repeat' split
                     all_goals exact h.of rfl rfl L0
  | delReact rx k => exact h.of rfl rfl L0
  | disconnect k => exact h.of rfl rfl (L1 _ trivial)
  | connect d => exact h.of rfl rfl (L1 _ trivial)
  | beginRec d => exact h.of rfl rfl (L1 _ trivial)
  | endRec => exact h.of rfl rfl L0
  | takeTd e _ _ => exact h.of rfl rfl (L1 _ trivial)
  | takeTdDead e _ _ => exact h.of rfl rfl (L1 _ trivial)
  | setTd e F rest p _ _ _ => exact h.popRun rfl rfl (L1 _ trivial)
  | endDead e F rest _ _ _ =>
    refine h.popRun rfl rfl ⟨_, List.append_assoc _ _ _, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx <;> (rw [List.mem_singleton.mp hx]; trivial)
  | suspE e _ => exact h.of rfl rfl (L1 _ trivial)
  | clearKids e => exact h.of rfl rfl L0
  | detach e => exact h.of rfl rfl L0
  | clearDeps e _ => exact h.of rfl rfl L0
  | markDead e _ _ _ =>
    unfold markDead; split
    · exact h
    · exact h.of rfl rfl (L1 _ trivial)
  | popOwned d e _ => exact h.of rfl rfl L0
  | beginRound _ => exact h.of rfl rfl L0
  | endTrav _ => exact h.of rfl rfl L0
  | reach e _ => exact h.of rfl rfl L0

/-! ### Versions -/

theorem InvV.of {st st' : St V} (h : InvV st) (hw : st.wv ≤ st'.wv)
    (h0 : ∀ d, st'.nd ≤ d → (st'.ders d).ver = 0) (h1 : ∀ i, st'.sver i = st.sver i ∨ st'.sver i ≤ st'.wv) (h2 : ∀ d, (st'.ders d).ver = (st.ders d).ver ∨ (st'.ders d).ver ≤ st'.wv)
    (h3 : ∀ F, F ∈ st'.runs → F ∈ st.runs ∨ ∀ p, p ∈ F.acc → ∀ v, p.2 = some v → v ≤ st'.wv)
    (h4 : ∀ e p, p ∈ (st'.effs e).deps → p ∈ (st.effs e).deps ∨ p.ver ≤ st'.wv) : InvV st' := by
  refine ⟨fun i => ?_, fun d => ?_, h0, fun F hF p hp v hv => ?_, fun e p hp => ?_⟩
  · rcases h1 i with h' | h'
    · rw [h']; exact Nat.le_trans (h.src i) hw
    · exact h'
  · rcases h2 d with h' | h'
    · rw [h']; exact Nat.le_trans (h.der d) hw
    · exact h'
  · rcases h3 F hF with h' | h'
    · exact Nat.le_trans (h.acc F h' p hp v hv) hw
    · exact h' p hp v hv
  · rcases h4 e p hp with h' | h'
    · exact Nat.le_trans (h.dep e p h') hw
    · exact h'

theorem InvV.curVer {st : St V} (h : InvV st) (s : Sig) : st.curVer s ≤ st.wv := by
  cases s with
  | src i => exact h.src i
  | der d => exact h.der d

theorem setE_deps {st : St V} {e : Nat} {r : ER V} (hd : ∀ p, p ∈ r.deps → p ∈ (st.effs e).deps) (x : Nat) (p : Dp)
    (h : p ∈ (fset st.effs e r x).deps) : p ∈ (st.effs x).deps := by
  by_cases hx : x = e
  · subst hx; rw [fset_same] at h; exact hd p h
  · rwa [fset_ne _ _ hx] at h

theorem InvV.setE {st st' : St V} (h : InvV st) (e : Nat) (r : ER V) (he : st'.effs = fset st.effs e r)
    (hd : ∀ p, p ∈ r.deps → p ∈ (st.effs e).deps) (hs : st'.sver = st.sver) (hds : st'.ders = st.ders) (hnd : st'.nd = st.nd) (hw : st'.wv = st.wv)
    (hr : ∀ F, F ∈ st'.runs → F ∈ st.runs ∨ F.acc = []) : InvV st' := by
  refine h.of (by omega) (by rw [hds, hnd]; exact h.fresh) (fun i => .inl (by rw [hs])) (fun d => .inl (by rw [hds])) (fun F hF => ?_) (fun x p hp => ?_)
  · exact (hr F hF).imp id (fun h p hp => by rw [h] at hp; cases hp)
  · rw [he] at hp; exact .inl (setE_deps hd x p hp)

theorem InvV.setD {st st' : St V} (h : InvV st) (d : Nat) (r : DR V) (he : st'.ders = fset st.ders d r)
    (hd : r.ver = (st.ders d).ver) (hs : st'.sver = st.sver) (hds : st'.effs = st.effs) (hnd : st'.nd = st.nd) (hw : st'.wv = st.wv)
    (hr : st'.runs = st.runs) : InvV st' := by
  have hv : ∀ x, (st'.ders x).ver = (st.ders x).ver := by
    intro x; rw [he]; exact fset_get _ _ _ (fun r : DR V => r.ver) hd x
  exact h.of (by omega) (fun x hx => by rw [hv]; exact h.fresh x (by omega)) (fun i => .inl (by rw [hs])) (fun x => .inl (hv x))
    (fun F hF => .inl (by rwa [hr] at hF)) (fun x p hp => .inl (by rwa [hds] at hp))

theorem InvV.ownS {st : St V} (h : InvV st) (tr : Bool) (s : Sig) : InvV (ownS tr s st) := by
  unfold Pkg05DerivedEffects04.ownS; split
  · rename_i F rest hr
    refine h.of (Nat.le_refl _) h.fresh (fun _ => .inl rfl) (fun _ => .inl rfl) (fun G hG => ?_) (fun _ _ h => .inl h)
    rcases List.mem_cons.mp hG with rfl | hG
    · exact .inr (h.acc F (by rw [hr]; exact List.mem_cons_self))
    · exact .inl (by rw [hr]; exact List.mem_cons_of_mem _ hG)
  · exact h

theorem mic_invV {st st' : St V} (m : Mic cf lv st st') (h : InvV st) : InvV st' := by
  have hid : ∀ {l : List Run} {F : Run}, F ∈ l → F ∈ l ∨ F.acc = [] := fun h => .inl h
  cases m with
  | note e _ => exact ⟨h.1, h.2, h.3, h.4, h.5⟩
  | setSrc i v =>
    refine h.of (Nat.le_succ _) h.fresh (fun x => ?_) (fun _ => .inl rfl) (fun _ h => .inl h) (fun _ _ h => .inl h)
    by_cases hx : x = i
    · subst hx; exact .inr (by simp [setSrc, St.emit])
    · exact .inl (fset_ne _ _ hx)
  | newSrc tr v => exact InvV.ownS (st := { st with sval := fset st.sval st.ns v, ns := st.ns + 1 }) ⟨h.1, h.2, h.3, h.4, h.5⟩ _ _
  | newDer tr fn ae =>
    refine InvV.ownS (st := { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 }) ?_ _ _
    refine h.of (Nat.le_refl _) (fun x hx => ?_) (fun _ => .inl rfl) (fun x => ?_) (fun _ h => .inl h) (fun _ _ h => .inl h)
    · dsimp only at hx ⊢; rw [fset_ne _ _ (by omega)]; exact h.fresh x (by omega)
    by_cases hx : x = st.nd
    · subst hx; exact .inr (by simp)
    · exact .inl (by dsimp only; rw [fset_ne _ _ hx])
  | newEff kind fn c _ =>
    have hv : ∀ x, ((newEff kind fn c st).ders x).ver = (st.ders x).ver := by
      intro x; unfold newEff; dsimp only [St.emit]
      cases makerOf c st with
      | none => rfl
      | some d =>
        dsimp only; split
        · rfl
        · by_cases hx : x = d
          · subst hx; rw [fset_same]
          · rw [fset_ne _ _ hx]
    refine h.of (Nat.le_refl _) (fun x hx => by rw [hv]; exact h.fresh x hx) (fun _ => .inl rfl) (fun x => .inl (hv x)) (fun _ h => .inl h) (fun x p hp => .inl ?_)
    · change p ∈ (fset st.effs st.ne _ x).deps at hp
      by_cases hx : x = st.ne
      · subst hx; rw [fset_same] at hp; cases hp
      · rwa [fset_ne _ _ hx] at hp
  | attach p e _ =>
    unfold attach; split
    · exact h.setE _ _ rfl (fun _ h => h) rfl rfl rfl rfl (fun _ => hid)
    · exact h
  | track s =>
    unfold track; split
    · exact h
    · rename_i F rest hr
      refine h.of (Nat.le_refl _) h.fresh (fun _ => .inl rfl) (fun _ => .inl rfl) (fun G hG => ?_) (fun _ _ h => .inl h)
      rcases List.mem_cons.mp hG with rfl | hG
      · refine .inr (fun p hp v hv => ?_)
        dsimp only at hp; unfold note at hp; split at hp
        · exact h.acc F (by rw [hr]; exact List.mem_cons_self) p hp v hv
        · rcases List.mem_append.mp hp with hp | hp
          · exact h.acc F (by rw [hr]; exact List.mem_cons_self) p hp v hv
          · rw [List.mem_singleton.mp hp] at hv; cases hv
      · exact .inl (by rw [hr]; exact List.mem_cons_of_mem _ hG)
  | stamp s =>
    refine h.of (Nat.le_refl _) h.fresh (fun _ => .inl rfl) (fun _ => .inl rfl) (fun G hG => ?_) (fun _ _ h => .inl h)
    change G ∈ onTop _ st.runs at hG
    cases hc : st.runs with
    | nil => rw [hc] at hG; cases hG
    | cons F rest =>
      rw [hc] at hG
      rcases List.mem_cons.mp hG with rfl | hG
      · refine .inr (fun p hp v hv => ?_)
        dsimp only at hp; unfold stamp at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hq' := h.acc F (by rw [hc]; exact List.mem_cons_self) q hq
        split at hv
        · dsimp only at hv
          cases h2 : q.2 with
          | some w => rw [h2] at hv; exact hq' v (by rw [h2]; exact hv)
          | none => rw [h2] at hv; cases hv; exact h.curVer s
        · exact hq' v hv
      · exact .inl (List.mem_cons_of_mem _ hG)
  | beginD d _ =>
    refine h.of (Nat.le_refl _) h.fresh (fun _ => .inl rfl) (fun _ => .inl rfl) (fun G hG => ?_) (fun _ _ h => .inl h)
    rcases List.mem_cons.mp hG with rfl | hG
    · exact .inr (fun p hp => by cases hp)
    · exact .inl hG
  | beginE e _ _ _ =>
    refine h.setE e _ rfl (fun _ h => h) rfl rfl rfl rfl (fun G hG => ?_)
    rcases List.mem_cons.mp hG with rfl | hG
    · exact .inr rfl
    · exact .inl hG
  | commitE e F rest hr _ _ =>
    unfold commitE; split
    · exact h
    · refine h.of (Nat.le_refl _) h.fresh (fun _ => .inl rfl) (fun _ => .inl rfl) (fun G hG => ?_) (fun x p hp => ?_)
      · have hG : G ∈ onTop (fun F => { F with done := true }) st.runs := hG
        rw [hr] at hG
        rcases List.mem_cons.mp hG with rfl | hG
        · exact .inr (h.acc F (by rw [hr]; exact List.mem_cons_self))
        · exact .inl (by rw [hr]; exact List.mem_cons_of_mem _ hG)
      change p ∈ (fset st.effs e _ x).deps at hp
      by_cases hx : x = e
      · subst hx; rw [fset_same] at hp; dsimp only at hp; unfold resolve at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        refine .inr ?_
        show q.2.getD _ ≤ st.wv
        cases h2 : q.2 with
        | some w => exact h.acc F (by rw [hr]; exact List.mem_cons_self) q hq w h2
        | none => exact h.curVer _
      · rw [fset_ne _ _ hx] at hp; exact .inl hp
  | commitD d F rest _ _ => exact h.setD d _ rfl rfl rfl rfl rfl rfl rfl
  | popRun =>
    exact h.of (Nat.le_refl _) h.fresh (fun _ => .inl rfl) (fun _ => .inl rfl) (fun F hF => .inl (List.mem_of_mem_tail hF)) (fun _ _ h => .inl h)
  | setVal d r hdn =>
    unfold setVal; split
    · exact h
    · refine h.of (Nat.le_succ _) (fun x hx => ?_) (fun _ => .inl rfl) (fun x => ?_) (fun _ h => .inl h) (fun _ _ h => .inl h)
      · dsimp only [St.setD] at hx ⊢; rw [fset_ne _ _ (by omega)]; exact h.fresh x hx
      by_cases hx : x = d
      · subst hx; exact .inr (by simp [St.setD])
      · exact .inl (by dsimp only [St.setD]; rw [fset_ne _ _ hx])
  | addReact rx s => unfold addReact; repeat' split
                     all_goals first | exact h | exact h.setD _ _ rfl rfl rfl rfl rfl rfl rfl
  | delReact rx k => exact h.setD _ _ rfl rfl rfl rfl rfl rfl rfl
  | disconnect k => exact h.setD _ _ rfl rfl rfl rfl rfl rfl rfl
  | connect d => exact h.setD _ _ rfl rfl rfl rfl rfl rfl rfl
  | beginRec d => exact ⟨h.1, h.2, h.3, h.4, h.5⟩
  | endRec => exact ⟨h.1, h.2, h.3, h.4, h.5⟩
  | takeTd e _ _ => exact h.setE e _ rfl (fun _ h => h) rfl rfl rfl rfl (fun _ => hid)
  | takeTdDead e _ _ => exact h.setE e _ rfl (fun _ h => by cases h) rfl rfl rfl rfl (fun _ => hid)
  | setTd e F rest p _ _ _ => exact h.setE e _ rfl (fun _ h => h) rfl rfl rfl rfl (fun F hF => .inl (List.mem_of_mem_tail hF))
  | endDead e F rest _ _ _ =>
    exact ⟨h.1, h.2, h.3, fun F hF => h.4 F (List.mem_of_mem_tail hF), h.5⟩
  | suspE e _ => exact h.setE e _ rfl (fun _ h => by cases h) rfl rfl rfl rfl (fun _ => hid)
  | clearKids e => exact h.setE e _ rfl (fun _ h => h) rfl rfl rfl rfl (fun _ => hid)
  | detach e => exact h.setE e _ rfl (fun _ h => h) rfl rfl rfl rfl (fun _ => hid)
  | clearDeps e _ => exact h.setE e _ rfl (fun _ h => by cases h) rfl rfl rfl rfl (fun _ => hid)
  | markDead e _ _ _ =>
    unfold markDead; split
    · exact h
    · exact h.setE e _ rfl (fun _ h => by cases h) rfl rfl rfl rfl (fun _ => hid)
  | popOwned d e _ => exact h.setD _ _ rfl rfl rfl rfl rfl rfl rfl
  | beginRound _ => exact ⟨h.1, h.2, h.3, h.4, h.5⟩
  | endTrav _ => exact ⟨h.1, h.2, h.3, h.4, h.5⟩
  | reach e _ => exact ⟨h.1, h.2, h.3, h.4, h.5⟩

/-! ### The whole invariant, for histories -/

/-- The invariant of the machine. -/
structure Inv (st : St V) : Prop where
  e : InvE st
  f : InvF st
  v : InvV st

theorem Steps.invAll {a b : St V} (h : Steps cf lv a b) (ha : Inv a) : Inv b :=
  ⟨h.inv ha.e, h.keep (fun _ _ => mic_invF) ha.f, h.keep (fun _ _ => mic_invV) ha.v⟩

/-- A state between two operations: the invariant holds, nothing runs and nothing is being connected. -/
structure Rest (st : St V) : Prop where
  inv : Inv st
  runs : st.runs = []
  recs : st.recs = []

theorem init_rest (cf : Cfg V) : Rest (init cf) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e h; cases h
    · intro e h; cases h
    · intro e h; cases h
    · exact List.nodup_nil
    · intro d e h; cases h
    · intro e d h; cases h
    · intro e k m p h; cases h
    · intro e h; cases h
    · intro e h; cases h
    · intro pre d r post h; simp [init] at h
  · refine ⟨?_, List.nodup_nil, ?_, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
  · refine ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => rfl, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ h; cases h

/-- The task that an operation performs. -/
def Op.task : Op V → Task V
  | .handler p => .exec .top p
  | .flush => .flush

theorem Op.pre {st : St V} (o : Op V) (h : st.runs = []) : Pre o.task st := by
  cases o with
  | handler p => trivial
  | flush => exact h

/-- One operation is a sequence of primitive changes. -/
theorem step_steps {st : St V} (h : Rest st) (n : Nat) (o : Op V) :
    Steps cf 3 st (step cf n o st) ∧ Shape st (step cf n o st) := by
  have k := (go_good cf n o.task st h.inv.e (o.pre h.runs)).1
  cases o with
  | handler p =>
    have k' := (k.mono (Nat.zero_le 3)).trans (noteOk (cf := cf) (lv := 3) _ (e := .out (outOf (go cf n (.exec .top p) st).2)) rfl)
    exact ⟨k'.steps, k'.shape⟩
  | flush =>
    have k1 : Ok cf 3 (go cf n .flush st).1 (endTrav (go cf n .flush st).1) := (Mic.endTrav (Nat.le_refl 3)).ok rfl rfl
    have k' := (k.trans k1).trans (noteOk _ (e := .out (outOf (go cf n .flush st).2)) rfl)
    exact ⟨k'.steps, k'.shape⟩

theorem step_rest {st : St V} (h : Rest st) (n : Nat) (o : Op V) : Rest (step cf n o st) := by
  obtain ⟨a, b⟩ := step_steps (cf := cf) h n o
  exact ⟨a.invAll h.inv, b.nil h.runs, b.2.trans h.recs⟩

/-- **Every history of operations** (`steps`: event handlers with any code, and flushes) is a sequence of primitive
  changes, and the invariant holds after it. -/
theorem steps_ok (n : Nat) (ops : List (Op V)) : ∀ st : St V, Rest st →
    Steps cf 3 st (steps cf n ops st) ∧ Rest (steps cf n ops st) := by
  induction ops with
  | nil => intro st h; exact ⟨.refl, h⟩
  | cons o ops ih =>
    intro st h
    have h1 := step_rest (cf := cf) h n o
    obtain ⟨a, b⟩ := ih _ h1
    exact ⟨(step_steps h n o).1.trans a, b⟩

end SvelteReactivity.Pkg05DerivedEffects04
