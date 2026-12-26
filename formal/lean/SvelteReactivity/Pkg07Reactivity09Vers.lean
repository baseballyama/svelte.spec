/-
  Annex D.1, package 07-reactivity-09: versions and scheduling. In every state of the machine, a live effect of which a source
  among the dependencies has another version than its last run saw is not clean, and it is scheduled (`InvV`), unless
  its last run threw or a flush that ended with an exception dropped it.

  Clause references: those of `Pkg07Reactivity09Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity09Inv

namespace SvelteReactivity.Pkg07Reactivity09

open SvelteReactivity

variable {V : Type} {cf : Cfg V}

/-- An effect that is waiting to run is scheduled, and one that has an outdated source among its dependencies is waiting. -/
def EffOK (st : St V) (e : Nat) : Prop :=
  (st.effs e).dead = false → (st.effs e).kind ≠ .eager → (st.effs e).lost = false →
    ((st.effs e).status ≠ .clean → e ∈ st.sched ∨ e ∈ st.coll) ∧
    (st.runningRx (.eff e) = false → ∀ p ∈ (st.effs e).deps, ∀ i, p.sig = .src i → p.ver ≠ st.sver i → (st.effs e).status ≠ .clean)

/-- The versions recorded by a run in progress. -/
def RunOK (st : St V) (F : Run) : Prop :=
  F.start ≤ st.wv ∧ ∀ p ∈ F.acc, ∀ i, p.sig = .src i → p.ver ≤ st.wv ∧ (p.ver = st.sver i ∨ F.start < st.sver i)

/-- Versions and scheduling. -/
structure InvV (st : St V) : Prop where
  vle : ∀ i, st.sver i ≤ st.wv
  runs : ∀ F ∈ st.runs, RunOK st F
  depv : ∀ e, ∀ p ∈ (st.effs e).deps, ∀ i, p.sig = .src i → p.ver ≤ st.wv
  out : ∀ e, st.ne ≤ e → (st.effs e).dead = true
  eff : ∀ e, EffOK st e

/-- The fields of a run that `InvV` is about. -/
def Run.vcore (F : Run) : Rx × Nat × List Dp := (F.rx, F.start, F.acc)

theorem vcore_mem {l l' : List Run} (h : l'.map Run.vcore = l.map Run.vcore) {F : Run} (hF : F ∈ l') :
    ∃ G ∈ l, G.rx = F.rx ∧ G.start = F.start ∧ G.acc = F.acc := by
  have : F.vcore ∈ l.map Run.vcore := h ▸ List.mem_map_of_mem hF
  obtain ⟨G, hG, he⟩ := List.mem_map.mp this
  simp only [Run.vcore, Prod.mk.injEq] at he
  exact ⟨G, hG, he⟩

theorem running_iff {st : St V} {x : Rx} : st.runningRx x = true ↔ ∃ F ∈ st.runs, F.rx = x := by
  simp [St.runningRx, List.any_eq_true]

theorem vcore_running {a b : St V} (h : b.runs.map Run.vcore = a.runs.map Run.vcore) (x : Rx) : b.runningRx x = a.runningRx x := by
  have H : ∀ a b : St V, b.runs.map Run.vcore = a.runs.map Run.vcore → b.runningRx x = true → a.runningRx x = true := by
    intro a b h hx
    obtain ⟨F, hF, e⟩ := running_iff.mp hx
    obtain ⟨G, hG, e1, _⟩ := vcore_mem h hF
    exact running_iff.mpr ⟨G, hG, e1.trans e⟩
  cases ha : a.runningRx x with
  | true => exact H b a h.symm ha
  | false => cases hb : b.runningRx x with
    | false => rfl
    | true => rw [H a b h hb] at ha; cases ha

theorem RunOK.of {a b : St V} (hw : b.wv = a.wv) (hs : b.sver = a.sver) {F G : Run} (h : RunOK a G) (h1 : G.start = F.start)
    (h2 : G.acc = F.acc) : RunOK b F := by
  unfold RunOK at h ⊢; rw [hw, hs, ← h1, ← h2]; exact h

/-- `InvV` for a change that writes no source and starts and ends no run. -/
theorem InvV.keep {a b : St V} (h : InvV a) (hr : b.runs.map Run.vcore = a.runs.map Run.vcore) (hw : b.wv = a.wv)
    (hs : b.sver = a.sver) (hn : ∀ e, b.ne ≤ e → (b.effs e).dead = true) (hd : ∀ e, (b.effs e).deps = (a.effs e).deps ∨ (b.effs e).deps = [])
    (he : ∀ e, EffOK a e → EffOK b e) : InvV b where
  vle := by rw [hw, hs]; exact h.vle
  runs := by
    intro F hF; obtain ⟨G, hG, _, h1, h2⟩ := vcore_mem hr hF; exact (h.runs G hG).of hw hs h1 h2
  depv := by
    intro e p hp; rw [hw]
    rcases hd e with hd | hd
    · exact h.depv e p (hd ▸ hp)
    · rw [hd] at hp; cases hp
  out := hn
  eff := fun e => he e (h.eff e)

/-- An effect whose record, up to its children, is the same, and that is in the lists if it was. -/
theorem EffOK.same {a b : St V} {e : Nat} (h : EffOK a e) (hr : b.runningRx (.eff e) = a.runningRx (.eff e)) (hs : b.sver = a.sver)
    (h1 : (b.effs e).deps = (a.effs e).deps) (h2 : (b.effs e).status = (a.effs e).status) (h3 : (b.effs e).kind = (a.effs e).kind)
    (h4 : (b.effs e).dead = false → (a.effs e).dead = false) (h5 : (b.effs e).lost = (a.effs e).lost)
    (h6 : (b.effs e).dead = false → (b.effs e).status ≠ .clean → e ∈ a.sched ∨ e ∈ a.coll → e ∈ b.sched ∨ e ∈ b.coll) : EffOK b e := by
  intro d k l
  obtain ⟨x, y⟩ := h (h4 d) (h3 ▸ k) (h5 ▸ l)
  exact ⟨fun hc => h6 d hc (x (h2 ▸ hc)), fun hx p hp i hi hv => by rw [h2]; exact y (hr ▸ hx) p (h1 ▸ hp) i hi (hs ▸ hv)⟩

theorem noteWrite_vcore (i : Nat) (st : St V) : (noteWrite i st).runs.map Run.vcore = st.runs.map Run.vcore := by
  unfold noteWrite; split
  · rename_i h; rw [h]; rfl
  · rfl

theorem pass_vcore (ws : List Nat) (l : List Run) : (pass ws l).map Run.vcore = l.map Run.vcore := by cases l <;> rfl

theorem ownS_v {c : St V} (s : Sig) (h : InvV c) : InvV (ownS s c) := by
  unfold ownS; split
  · rename_i F rest hr
    refine h.keep ?_ rfl rfl h.out (fun _ => .inl rfl) (fun e he => he.same (vcore_running ?_ _) rfl rfl rfl rfl id rfl (fun _ _ => id)) <;>
      (rw [hr]; rfl)
  · exact h

theorem drop_v {a : St V} (h : InvV a) (e : Nat) : InvV (drop e a) := by
  unfold drop; split
  · rename_i hc
    refine h.keep rfl rfl rfl h.out (fun _ => .inl rfl) (fun x hx => hx.same rfl rfl rfl rfl rfl id rfl ?_)
    intro hd hs hm
    have hne : x ≠ e := by
      intro heq; subst heq
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      exact hc.elim (fun hc => by rw [hd] at hc; cases hc) hs
    simp only [List.mem_filter, hne, ne_eq, not_false_eq_true, decide_true, and_true]; exact hm
  · exact h

theorem srcsCurrent_iff {st : St V} {ps : List Dp} : srcsCurrent st ps = true ↔ ∀ p ∈ ps, ∀ i, p.sig = .src i → st.sver i = p.ver := by
  unfold srcsCurrent
  rw [List.all_eq_true]
  constructor
  · intro h p hp i hi; have := h p hp; rw [hi] at this; exact of_decide_eq_true this
  · intro h p hp
    cases hs : p.sig with
    | src i => exact decide_eq_true (h p hp i hs)
    | der d => rfl

theorem reach_direct (st : St V) (n : Nat) {ps : List Dp} {s : Sig} (h : hasSig ps s = true) : reach st n ps s = true := by
  cases n <;> simp [reach, h]

theorem mark_effs (i : Nat) (st : St V) (x : Nat) :
    (mark i st).effs x = if hits i st x then { st.effs x with status := marked i (st.effs x) } else st.effs x := rfl

theorem marked_ne (i : Nat) (r : ER V) : marked i r ≠ .clean := by unfold marked; repeat' split
                                                                   all_goals decide

theorem not_ownsRunning {st : St V} {x : Nat} (h : st.runningRx (.eff x) = false) (i : Nat) : st.ownsRunning x i = false := by
  refine Bool.eq_false_iff.mpr (fun hc => ?_)
  obtain ⟨F, hF, hq⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  rw [running_iff.mpr ⟨F, hF, hq.1⟩] at h; cases h

/-- MarkReactions schedules every effect that it reaches, unless it is `dirty` already. -/
theorem mark_sched {i : Nat} {st : St V} {x : Nat} (hh : hits i st x = true) (hk : (st.effs x).kind ≠ .eager)
    (hs : (st.effs x).status ≠ .dirty) : x ∈ (mark i st).sched := by
  have hx : x < st.ne := by unfold hits at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; exact hh.1.1.1
  by_cases hm : x ∈ st.sched
  · exact List.mem_append_left _ hm
  · refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range.mpr hx, ?_⟩)
    simp [hh, hk, hs, hm]

/-- A write to the source `i` keeps `InvV`. -/
theorem wr_v {a : St V} (h : InvV a) (i : Nat) (v : V) : InvV (wr i v a) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := noteWrite_rest i (mark i (put i v a))
  have hc : (wr i v a).runs.map Run.vcore = a.runs.map Run.vcore := noteWrite_vcore i _
  have hsv : ∀ j, (wr i v a).sver j = if j = i then a.wv + 1 else a.sver j := by intro j; unfold wr; rw [e8]; rfl
  have hwv : (wr i v a).wv = a.wv + 1 := by unfold wr; rw [e10]; rfl
  have heff : ∀ x, (wr i v a).effs x = (mark i (put i v a)).effs x := by intro x; unfold wr; rw [e1]
  have hsc : (wr i v a).sched = (mark i (put i v a)).sched := by unfold wr; rw [e11]
  have hco : (wr i v a).coll = a.coll := by unfold wr; rw [e12]; rfl
  have hsub : ∀ x ∈ a.sched, x ∈ (wr i v a).sched := by intro x hx; rw [hsc]; exact List.mem_append_left _ hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [hsv, hwv]; split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (h.vle j)
  · intro F hF
    obtain ⟨G, hG, _, h1, h2⟩ := vcore_mem hc hF
    obtain ⟨x, y⟩ := h.runs G hG
    unfold RunOK; rw [← h1, ← h2, hwv]
    refine ⟨by omega, fun p hp j hj => ?_⟩
    obtain ⟨y1, y2⟩ := y p hp j hj
    rw [hsv]
    refine ⟨by omega, ?_⟩
    split
    · exact .inr (by omega)
    · exact y2
  · intro e p hp j hj
    rw [heff, (mark_dl i (put i v a) e).1] at hp
    rw [hwv]; exact Nat.le_succ_of_le (h.depv e p hp j hj)
  · intro e he
    have hne : (wr i v a).ne = a.ne := by unfold wr; rw [e7]; rfl
    rw [hne] at he
    have := h.out e he
    rw [heff, mark_effs]; split <;> exact this
  · intro x
    have H := h.eff x
    unfold EffOK
    rw [heff, vcore_running hc, mark_effs]
    by_cases hh : hits i (put i v a) x = true
    · rw [ite_eq_left hh]
      intro d k l
      obtain ⟨K, _⟩ := H d k l
      refine ⟨fun _ => ?_, fun _ _ _ _ _ _ => marked_ne _ _⟩
      by_cases hs : (a.effs x).status = .dirty
      · rcases K (by rw [hs]; decide) with hm | hm
        · exact .inl (hsub x hm)
        · exact .inr (by rw [hco]; exact hm)
      · exact .inl (by rw [hsc]; exact mark_sched hh k hs)
    · rw [ite_eq_right hh]
      intro d k l
      obtain ⟨K, J⟩ := H d k l
      refine ⟨fun hs => ?_, fun hr p hp j hj hv => ?_⟩
      · rcases K hs with hm | hm
        · exact .inl (hsub x hm)
        · exact .inr (by rw [hco]; exact hm)
      · by_cases hij : j = i
        · subst hij
          refine absurd ?_ hh
          have hx : x < a.ne := by
            apply Classical.byContradiction; intro hn
            have d' : (a.effs x).dead = false := d
            rw [h.out x (by omega)] at d'; cases d'
          have hrd : reach (put j v a) (put j v a).nd ((put j v a).effs x).deps (.src j) = true :=
            reach_direct _ _ (hasSig_iff.mpr ⟨p, hp, hj⟩)
          have hd' : ((put j v a).effs x).dead = false := d
          have hr' : (put j v a).runningRx (.eff x) = false := hr
          have hx' : x < (put j v a).ne := hx
          unfold hits; simp [hrd, hd', hr', hx', not_ownsRunning hr']
        · refine J hr p hp j hj ?_
          rw [hsv, ite_eq_right hij] at hv; exact hv

/-- The [[Status]] at the end of a run: not clean if a source that the run does not own has another version than the run
  read. -/
theorem endStatus_stale {st : St V} {F : Run} {s : Status} {p : Dp} {i : Nat} (hp : p ∈ F.acc) (hi : p.sig = .src i)
    (hv : p.ver ≠ st.sver i) (hs : F.start < st.sver i) (ho : Sig.src i ∉ F.own) : endStatus st F s ≠ .clean := by
  have hx : F.acc.any (fun p => decide (st.curVer p.sig ≠ p.ver) && foreign st F (st.nd + 1) p.sig) = true := by
    refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
    rw [hi]; simp [St.curVer, foreign, hs, ho, Ne.symm hv]
  unfold endStatus
  cases s with
  | dirty => dsimp only; split <;> decide
  | maybeDirty => intro h; cases h
  | clean =>
    dsimp only
    split
    · decide
    · split
      · decide
      · decide

theorem not_running_cons {st : St V} {F : Run} {rest : List Run} (hr : st.runs = F :: rest) {x : Nat} (hx : F.rx ≠ .eff x)
    {b : St V} (hb : b.runs.map Run.vcore = rest.map Run.vcore) (h : b.runningRx (.eff x) = false) : st.runningRx (.eff x) = false := by
  cases hs : st.runningRx (.eff x) with
  | false => rfl
  | true =>
    obtain ⟨G, hG, e⟩ := running_iff.mp hs
    rw [hr] at hG
    rcases List.mem_cons.mp hG with rfl | hG
    · exact absurd e hx
    · obtain ⟨G', h1, e1, _⟩ := vcore_mem hb.symm hG
      rw [running_iff.mpr ⟨G', h1, e1.trans e⟩] at h; cases h

theorem step_invV {fl : Bool} {a b : St V} (m : Step cf fl a b) (hL : InvL a) (h : InvV a) : InvV b := by
  cases m with
  | say v => exact h.keep rfl rfl rfl h.out (fun _ => .inl rfl) (fun _ he => he.same rfl rfl rfl rfl rfl id rfl (fun _ _ => id))
  | newSrc v =>
    refine ownS_v _ ?_
    have hns : ∀ r s, Records a.log r (.src s) → s ≠ a.ns := by
      intro r s hr he; subst he
      have := (hL.readlt r _ _ hr.1).2; simp [St.has] at this
    have hacc : ∀ F ∈ a.runs, ∀ p ∈ F.acc, ∀ i, p.sig = .src i → i ≠ a.ns := fun F hF p hp i hi =>
      hns F.id i ((hL.acc F hF _).mp (hasSig_iff.mpr ⟨p, hp, hi⟩))
    have hdep : ∀ e, ∀ p ∈ (a.effs e).deps, ∀ i, p.sig = .src i → i ≠ a.ns := by
      intro e p hp i hi
      have := hL.effs e
      cases hl : (a.effs e).last with
      | none => rw [hl] at this; rw [show (a.effs e).deps = [] from this] at hp; cases hp
      | some r => rw [hl] at this; exact hns r i ((this.2.2 _).mp (hasSig_iff.mpr ⟨p, hp, hi⟩))
    refine ⟨fun i => ?_, fun F hF => ?_, h.depv, h.out, fun e => ?_⟩
    · by_cases hi : i = a.ns
      · subst hi; simp
      · simp only [fset_ne _ _ hi]; exact h.vle i
    · refine ⟨(h.runs F hF).1, fun p hp i hi => ?_⟩
      simp only [fset_ne _ _ (hacc F hF p hp i hi)]; exact (h.runs F hF).2 p hp i hi
    · intro d k l
      obtain ⟨K, J⟩ := h.eff e d k l
      refine ⟨K, fun hr p hp i hi hv => J hr p hp i hi ?_⟩
      simp only [fset_ne _ _ (hdep e p hp i hi)] at hv; exact hv
  | newDer fn =>
    exact ownS_v _ (h.keep rfl rfl rfl h.out (fun _ => .inl rfl) (fun _ he => he.same rfl rfl rfl rfl rfl id rfl (fun _ _ => id)))
  | newEff kind fn =>
    refine h.keep rfl rfl rfl (fun e he => ?_) (fun e => ?_) (fun e he => ?_)
    · simp only [newEff] at he ⊢; rw [fset_ne _ _ (by omega)]; exact h.out e (by omega)
    · by_cases hx : e = a.ne
      · subst hx; exact .inr (by simp [newEff])
      · exact .inl (by simp [newEff, fset_ne _ _ hx])
    · by_cases hx : e = a.ne
      · subst hx
        intro d k l
        refine ⟨fun hs => ?_, fun _ p hp => by simp [newEff] at hp⟩
        by_cases hk : kind = .user
        · exact .inl (by simp [newEff, hk])
        · exact absurd (by simp [newEff, hk]) hs
      · have hr : (newEff kind fn a).effs e = a.effs e := by simp [newEff, fset_ne _ _ hx]
        refine he.same rfl rfl (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]; exact id) (by rw [hr]) (fun _ _ hm => ?_)
        refine hm.imp (fun hm => ?_) id
        simp only [newEff]; split
        · exact List.mem_append_left _ hm
        · exact hm
  | attach e =>
    unfold attach; split
    · rename_i p _
      have F : ∀ {β : Type} (g : ER V → β), (∀ r : ER V, ∀ l, g { r with kids := l } = g r) → ∀ x,
          g ((a.setE p { a.effs p with kids := (a.effs p).kids ++ [e] }).effs x) = g (a.effs x) :=
        fun g hg x => fset_same_fields g a.effs p _ (hg _ _) x
      refine h.keep rfl rfl rfl (fun x hx => ?_) (fun x => .inl (F (·.deps) (fun _ _ => rfl) x)) (fun x hx => ?_)
      · rw [F (·.dead) (fun _ _ => rfl)]; exact h.out x hx
      · exact hx.same rfl rfl (F (·.deps) (fun _ _ => rfl) x) (F (·.status) (fun _ _ => rfl) x) (F (·.kind) (fun _ _ => rfl) x)
          (fun hd => by rw [F (·.dead) (fun _ _ => rfl) x] at hd; exact hd) (F (·.lost) (fun _ _ => rfl) x) (fun _ _ => id)
    · exact h
  | record u s hs =>
    unfold record; split
    · rename_i F rest hr
      have hR : ∀ x, St.runningRx ({ a with runs := { F with acc := if (u || F.own.contains s || hasSig F.acc s) = true then F.acc
          else F.acc ++ [(⟨s, a.curVer s⟩ : Dp)] } :: rest }.emit (.read F.id s u)) x = a.runningRx x := by
        intro x; simp only [St.runningRx, St.emit]; rw [hr]; simp
      refine ⟨h.vle, fun G hG => ?_, h.depv, h.out, fun e => (h.eff e).same (hR _) rfl rfl rfl rfl id rfl (fun _ _ => id)⟩
      have hF := h.runs F (by rw [hr]; exact List.mem_cons_self)
      rcases List.mem_cons.mp hG with rfl | hG
      · refine ⟨hF.1, fun p hp i hi => ?_⟩
        dsimp only at hp
        split at hp
        · exact hF.2 p hp i hi
        · rcases List.mem_append.mp hp with hp | hp
          · exact hF.2 p hp i hi
          · rw [List.mem_singleton] at hp; subst hp; dsimp only at hi; subst hi
            exact ⟨h.vle i, .inl rfl⟩
      · exact h.runs G (by rw [hr]; exact List.mem_cons_of_mem _ hG)
    · exact h
  | wr i v hi => exact wr_v h i v
  | beginD d =>
    refine ⟨h.vle, fun F hF => ?_, h.depv, h.out, fun e => (h.eff e).same ?_ rfl rfl rfl rfl id rfl (fun _ _ => id)⟩
    · rcases List.mem_cons.mp hF with rfl | hF
      · exact ⟨Nat.le_refl _, fun p hp => by cases hp⟩
      · exact h.runs F hF
    · simp [St.runningRx, beginD, St.emit]
  | beginE e _ hdl =>
    have hR : ∀ x, x ≠ e → (beginE e a).runningRx (.eff x) = a.runningRx (.eff x) := by
      intro x hx; simp [St.runningRx, beginE, St.emit, Ne.symm hx]
    refine ⟨h.vle, fun F hF => ?_, fun x p hp => ?_, fun x hx => ?_, fun x => ?_⟩
    · rcases List.mem_cons.mp hF with rfl | hF
      · exact ⟨Nat.le_refl _, fun p hp => by cases hp⟩
      · exact h.runs F hF
    · have : p ∈ (a.effs x).deps := by
        rw [← fset_same_fields (·.deps) a.effs e { a.effs e with status := .clean, begun := true, lost := false } rfl x]; exact hp
      exact h.depv x p this
    · show (fset a.effs e _ x).dead = true
      rw [fset_same_fields (·.dead) a.effs e { a.effs e with status := .clean, begun := true, lost := false } rfl x]; exact h.out x hx
    · by_cases hx : x = e
      · subst hx
        intro _ _ _
        refine ⟨fun hs => absurd (by simp [beginE, St.emit]) hs, fun hr => ?_⟩
        have hr' : (beginE x a).runningRx (.eff x) = true := by simp [St.runningRx, beginE, St.emit]
        rw [hr'] at hr; cases hr
      · have hr : (beginE e a).effs x = a.effs x := by simp [beginE, St.emit, fset_ne _ _ hx]
        refine (h.eff x).same (hR x hx) rfl (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]; exact id) (by rw [hr]) (fun _ _ hm => ?_)
        simp only [beginE, St.emit, List.mem_filter, hx, ne_eq, not_false_eq_true, decide_true, and_true]; exact hm
  | endD v =>
    unfold endD; split
    · rename_i id d ae s acc own ws rest hr
      have hwle : a.wv ≤ (if sameVal cf (a.ders d).val v = true then a.wv else a.wv + 1) := by split <;> omega
      have hrc : (match v with | .ok _ => pass ws rest | .error _ => rest).map Run.vcore = rest.map Run.vcore := by
        split
        · exact pass_vcore _ _
        · rfl
      refine ⟨fun i => Nat.le_trans (h.vle i) hwle, fun G hG => ?_, fun e p hp i hi => Nat.le_trans (h.depv e p hp i hi) hwle, h.out, fun e => ?_⟩
      · obtain ⟨G', h1, _, e2, e3⟩ := vcore_mem hrc hG
        obtain ⟨x, y⟩ := h.runs G' (by rw [hr]; exact List.mem_cons_of_mem _ h1)
        unfold RunOK; rw [← e2, ← e3]
        exact ⟨Nat.le_trans x hwle, fun p hp i hi => ⟨Nat.le_trans (y p hp i hi).1 hwle, (y p hp i hi).2⟩⟩
      · intro dd k l
        obtain ⟨K, J⟩ := h.eff e dd k l
        exact ⟨K, fun hx => J (not_running_cons hr (by simp) hrc hx)⟩
    · exact h
  | endE =>
    unfold endE; split
    · rename_i F rest hr
      split
      · rename_i e hrx
        have hF : F ∈ a.runs := by rw [hr]; exact List.mem_cons_self
        dsimp only
        generalize hs : (if (a.effs e).kind = .eager then Status.clean else endStatus a F (a.effs e).status) = s
        refine ⟨h.vle, fun G hG => ?_, fun x p hp i hi => ?_, fun x hx => ?_, fun x => ?_⟩
        · obtain ⟨G', h1, _, e2, e3⟩ := vcore_mem (pass_vcore F.ws rest) hG
          exact (h.runs G' (by rw [hr]; exact List.mem_cons_of_mem _ h1)).of rfl rfl e2 e3
        · by_cases hx : x = e
          · subst hx; simp only [fset_same] at hp; exact ((h.runs F hF).2 p hp i hi).1
          · simp only [fset_ne _ _ hx] at hp; exact h.depv x p hp i hi
        · dsimp only
          rw [fset_same_fields (·.dead) a.effs e { a.effs e with deps := F.acc, last := some F.id, status := s } rfl x]; exact h.out x hx
        · by_cases hx : x = e
          · subst hx
            intro d k l
            simp only [fset_same] at d k l ⊢
            obtain ⟨K, _⟩ := h.eff x d k l
            refine ⟨fun hn => ?_, fun _ p hp i hi hv => ?_⟩
            · by_cases hc : (a.effs x).status = .clean
              · rw [ite_eq_left ⟨hn, hc⟩]; exact .inl (by simp)
              · refine (K hc).imp (fun hm => ?_) (fun hm => hm)
                split
                · exact List.mem_append_left _ hm
                · exact hm
            · rw [← hs, ite_eq_right k]
              have hac := (hL.acc F hF p.sig).mp (hasSig_iff.mpr ⟨p, hp, rfl⟩)
              have hown : Sig.src i ∉ F.own := fun ho => hac.2 ((hL.own F hF _).mp (by rw [hi]; exact ho))
              exact endStatus_stale hp hi hv (((h.runs F hF).2 p hp i hi).2.resolve_left hv) hown
          · intro d k l
            simp only [fset_ne _ _ hx] at d k l ⊢
            obtain ⟨K, J⟩ := h.eff x d k l
            refine ⟨fun hn => (K hn).imp (fun hm => ?_) (fun hm => hm), fun hy => J (not_running_cons hr ?_ (pass_vcore F.ws rest) hy)⟩
            · split
              · exact List.mem_append_left _ hm
              · exact hm
            · rw [hrx]; intro hh; injection hh with hh; exact hx hh.symm
      · exact h
    · exact h
  | endErr =>
    unfold endErr; split
    · rename_i F rest hr
      split
      · rename_i e hrx
        have hF : F ∈ a.runs := by rw [hr]; exact List.mem_cons_self
        refine ⟨h.vle, fun G hG => ?_, fun x p hp i hi => ?_, fun x hx => ?_, fun x => ?_⟩
        · exact (h.runs G (by rw [hr]; exact List.mem_cons_of_mem _ hG)).of rfl rfl rfl rfl
        · simp only [St.emit] at hp
          by_cases hx : x = e
          · subst hx; simp only [fset_same] at hp; exact ((h.runs F hF).2 p hp i hi).1
          · simp only [fset_ne _ _ hx] at hp; exact h.depv x p hp i hi
        · simp only [St.emit]
          rw [fset_same_fields (·.dead) a.effs e { a.effs e with deps := F.acc, last := some F.id, lost := true } rfl x]; exact h.out x hx
        · by_cases hx : x = e
          · subst hx; intro d k l; simp [St.emit] at l
          · intro d k l
            simp only [St.emit, fset_ne _ _ hx] at d k l ⊢
            obtain ⟨K, J⟩ := h.eff x d k l
            refine ⟨K, fun hy => J (not_running_cons hr ?_ (b := _) rfl hy)⟩
            rw [hrx]; intro hh; injection hh with hh; exact hx hh.symm
      · exact h
    · exact h
  | kill self e =>
    have F : ∀ {β : Type} (g : ER V → β), (∀ r : ER V, g { r with dead := true } = g r) → ∀ x, g ((kill self e a).effs x) = g (a.effs x) := by
      intro β g hg x; unfold kill; dsimp only; split
      · exact hg _
      · rfl
    have hd : ∀ x, ((kill self e a).effs x).dead = false → (a.effs x).dead = false := by
      intro x; unfold kill; dsimp only; split
      · intro h; cases h
      · exact id
    refine h.keep rfl rfl rfl (fun x hx => ?_) (fun x => .inl (F (·.deps) (fun _ => rfl) x)) (fun x hx => ?_)
    · cases hh : ((kill self e a).effs x).dead with
      | true => rfl
      | false => exact absurd (hd x hh) (by rw [h.out x hx]; decide)
    · exact hx.same rfl rfl (F (·.deps) (fun _ => rfl) x) (F (·.status) (fun _ => rfl) x) (F (·.kind) (fun _ => rfl) x) (hd x)
        (F (·.lost) (fun _ => rfl) x) (fun _ _ => id)
  | drop e => exact drop_v h e
  | settle e =>
    unfold settle; split
    · rename_i hc
      rw [srcsCurrent_iff] at hc
      refine drop_v (InvV.keep (b := a.setE e { a.effs e with status := .clean }) h rfl rfl rfl (fun x hx => ?_) (fun x => .inl ?_) (fun x hx => ?_)) e
      · show (fset a.effs e _ x).dead = true
        rw [fset_same_fields (·.dead) a.effs e { a.effs e with status := .clean } rfl x]; exact h.out x hx
      · exact fset_same_fields (·.deps) a.effs e { a.effs e with status := .clean } rfl x
      · by_cases hxe : x = e
        · subst hxe
          intro d k l
          refine ⟨fun hs => absurd (by simp [St.setE]) hs, fun _ p hp i hi hv => absurd ?_ hv⟩
          simp only [St.setE, fset_same] at hp
          exact (hc p hp i hi).symm
        · have hr : (a.setE e { a.effs e with status := .clean }).effs x = a.effs x := by simp [St.setE, fset_ne _ _ hxe]
          exact hx.same rfl rfl (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]; exact id) (by rw [hr]) (fun _ _ => id)
    · exact h
  | prune =>
    refine h.keep rfl rfl rfl h.out (fun _ => .inl rfl) (fun x hx => hx.same rfl rfl rfl rfl rfl id rfl (fun hd _ hm => ?_))
    refine hm.imp (fun hm => List.mem_filter.mpr ⟨hm, ?_⟩) id
    have hd : (a.effs x).dead = false := hd
    simp [hd]
  | takeUsers =>
    refine h.keep rfl rfl rfl h.out (fun _ => .inl rfl) (fun x hx => hx.same rfl rfl rfl rfl rfl id rfl (fun hd _ hm => ?_))
    simp only [takeUsers, List.mem_filter, List.mem_append]
    by_cases ho : x ∈ a.order
    · refine .inr (hm.symm.imp id (fun hm => ⟨ho, by simp [hm]⟩))
    · exact hm.imp (fun hm => ⟨hm, by simp [ho]⟩) .inl

/-- The invariants of the machine. -/
structure Inv (st : St V) : Prop where
  l : InvL st
  v : InvV st

theorem Steps.inv {fl : Bool} {a b : St V} (m : Steps cf fl a b) (h : Inv a) : Inv b := by
  induction m with
  | refl => exact h
  | snoc _ s ih => exact ⟨step_invL s ih.l, step_invV s ih.l ih.v⟩

theorem go_inv (n : Nat) (t : Task V) {st : St V} (h : Inv st) : Inv (go cf n t st).1 := (go_steps cf n t st).inv h

theorem emit_inv {st : St V} (h : Inv st) (x : Option (Err V)) : Inv (st.emit (.out x)) :=
  ⟨h.l.keep rfl rfl (Nat.le_refl _) (Nat.le_refl _) (l := [.out x]) rfl (by simp [quiet]) (fun _ => .inl ⟨rfl, rfl⟩) (fun _ => .inl ⟨rfl, rfl⟩),
   h.v.keep rfl rfl rfl h.v.out (fun _ => .inl rfl) (fun _ he => he.same rfl rfl rfl rfl rfl id rfl (fun _ _ => id))⟩

theorem abandon_effs (st : St V) (x : Nat) :
    (abandon st).effs x = if (st.sched ++ st.coll).contains x then { st.effs x with lost := true } else st.effs x := rfl

theorem abandon_inv {st : St V} (h : Inv st) : Inv (abandon st) := by
  have F : ∀ {β : Type} (g : ER V → β), (∀ r : ER V, g { r with lost := true } = g r) → ∀ x, g ((abandon st).effs x) = g (st.effs x) := by
    intro β g hg x; rw [abandon_effs]; split
    · exact hg _
    · rfl
  refine ⟨h.l.keep rfl rfl (Nat.le_refl _) (Nat.le_refl _) (l := (st.sched ++ st.coll).map .fail) rfl ?_
    (fun x => .inl ⟨F (·.deps) (fun _ => rfl) x, F (·.last) (fun _ => rfl) x⟩) (fun _ => .inl ⟨rfl, rfl⟩),
   h.v.keep rfl rfl rfl (fun x hx => ?_) (fun x => .inl (F (·.deps) (fun _ => rfl) x)) (fun x hx => ?_)⟩
  · intro e he; obtain ⟨x, _, rfl⟩ := List.mem_map.mp he; rfl
  · rw [F (·.dead) (fun _ => rfl)]; exact h.v.out x hx
  · intro d k l
    rw [abandon_effs] at l
    split at l
    · cases l
    · rename_i hc
      obtain ⟨K, J⟩ := hx (F (·.dead) (fun _ => rfl) x ▸ d) (F (·.kind) (fun _ => rfl) x ▸ k) l
      rw [F (·.status) (fun _ => rfl) x, F (·.deps) (fun _ => rfl) x]
      refine ⟨fun hs => absurd (K hs) ?_, J⟩
      simpa [List.contains_iff_mem, not_or] using hc

theorem init_inv (cf : Cfg V) : Inv (init cf) := by
  refine ⟨⟨by simp [init], ?_, ?_, ?_, ?_, ?_, ?_, fun e => rfl, fun d => rfl⟩, ⟨fun i => Nat.le_refl _, ?_, ?_, fun e _ => rfl, ?_⟩⟩
  · intro F hF; cases hF
  · intro r s h; cases h
  · intro r s u h; cases h
  · intro F hF; cases hF
  · intro F hF; cases hF
  · intro r r' s h; cases h
  · intro F hF; cases hF
  · intro e p hp; cases hp
  · intro e d; cases d

theorem step_inv (n : Nat) (o : Op V) {st : St V} (h : Inv st) : Inv (step cf n o st) := by
  cases o with
  | handler p => exact emit_inv (go_inv n _ h) _
  | flush =>
    have := go_inv (cf := cf) n .flush h
    simp only [step]; split
    · rename_i st' o he; rw [he] at this; exact emit_inv this _
    · rename_i st' x he; rw [he] at this; exact emit_inv (abandon_inv this) _

/-- **The invariants hold in every state of every history**: any programs run as event handlers, and flushes. -/
theorem steps_inv (n : Nat) (ops : List (Op V)) {st : St V} (h : Inv st) : Inv (steps cf n ops st) := by
  induction ops generalizing st with
  | nil => exact h
  | cons o ops ih => exact ih (step_inv n o h)

/-- Between two operations no run is in progress. -/
theorem steps_idle (n : Nat) (ops : List (Op V)) {st : St V} (h : st.runs = []) : (steps cf n ops st).runs = [] := by
  induction ops generalizing st with
  | nil => exact h
  | cons o ops ih =>
    refine ih ?_
    cases o with
    | handler p => exact (go_shape cf n (.exec p) st).nil h
    | flush =>
      have := (go_shape cf n .flush st).nil h
      simp only [step]; split <;> (rename_i he; rw [he] at this; exact this)

end SvelteReactivity.Pkg07Reactivity09
