/-
  Annex D.6 (SvelteRender), work package 12-events-04: the invariant of the elements, effects and memos, and
  the handlers of an element without a merged object.

  * `WF`: the invariant (`wf_moves`, `wf_reach`).
  * `Listens`: an element without a merged object has exactly one handler for an event attribute. It has it from
    its creation on (`listens_create`, `listens_moves`): a handler function is created once.
  * `noWarn_moves`: in production mode no warning is ever emitted.
-/
import SvelteRender.Pkg12Events04Moves

namespace SvelteRender.Pkg12Events04

open SvelteRender.Pkg12Events02 (eventAttributeTarget isDelegatedEventType)
open SvelteRender.Unify.Spread (evKey ElS)

variable {P : Pr}

/-- The invariant of an element `el` with the number `x`. -/
structure WFEl (s : St) (x : Nat) (el : El) : Prop where
  lt : x < s.ne
  par : ∀ p, el.parent = some p → p < x
  lis : ∀ l ∈ el.lis, ∀ m e, l.h = .memo m e → m < s.nm ∧ (s.ders (.memo m)).owner = some (x, l.key)
  ents : ∀ k m, (k, Ent.memo m) ∈ el.ents → m < s.nm ∧ (s.ders (.memo m)).owner = none

/-- The invariant of a run. -/
structure WF (P : Pr) (s : St) : Prop where
  inv : SInv P s
  bound : Bound s
  els : ∀ x el, s.els x = some el → WFEl s x el
  job : ∀ f x, (s.effs f).job = .attrs x → f < s.nf ∧ ∃ el, s.els x = some el ∧ el.merges = true
  uniq : ∀ f g x, (s.effs f).job = .attrs x → (s.effs g).job = .attrs x → f = g

theorem wf_init : WF P P.init := by
  refine ⟨⟨fun _ => Nat.le_refl _, fun k => ?_, fun k d hd => ?_, fun d hd => (by cases hd), fun f d hd => (by cases hd),
    fun k v hv => ?_⟩, ⟨fun m _ => rfl, fun m _ => rfl, fun k d hd => ?_, fun d hd => (by cases hd), fun f d hd => (by cases hd)⟩,
    fun x el h => (by cases h), fun f x h => (by cases h), fun f g x h => (by cases h)⟩
  · cases k <;> exact Nat.le_refl _
  · cases k <;> cases hd
  · cases k <;> cases hv
  · cases k <;> cases hd

theorem WFEl.keep {s s' : St} (k : Keep s s') (hn : s.ne ≤ s'.ne) {x : Nat} {el : El} (h : WFEl s x el) :
    WFEl s' x el :=
  ⟨Nat.lt_of_lt_of_le h.lt hn, h.par, fun l hl m e he => by
    have := h.lis l hl m e he
    exact ⟨Nat.lt_of_lt_of_le this.1 k.nm, (k.memo m this.1).2.trans this.2⟩, fun i m hm => by
    have := h.ents i m hm
    exact ⟨Nat.lt_of_lt_of_le this.1 k.nm, (k.memo m this.1).2.trans this.2⟩⟩

theorem spreadEv_mem (pv : String → Val) (ls : List Lis) (p : String × Val) (l : Lis)
    (h : l ∈ spreadEv pv ls p) : l ∈ ls ∨ (∃ v, l = lisOf p.1 v ∧ ∀ m e, v ≠ .memo m e) := by
  unfold spreadEv at h
  dsimp only at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact .inl (List.mem_filter.mp h).1
    · split at h
      · cases h
      · exact .inr ⟨_, List.mem_singleton.mp h, fun _ _ h => by cases h⟩
  · split at h
    · split at h
      · exact .inl h
      · exact .inl (List.mem_filter.mp h).1
    · split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr ⟨_, List.mem_singleton.mp h, fun _ _ h => by cases h⟩

theorem spreadEvs_mem (pv : String → Val) : ∀ (ps : List (String × Val)) (ls : List Lis) (l : Lis),
    l ∈ ps.foldl (spreadEv pv) ls → l ∈ ls ∨ (∃ k v, l = lisOf k v ∧ ∀ m e, v ≠ .memo m e)
  | [], ls, l, h => .inl h
  | p :: ps, ls, l, h => by
    rcases spreadEvs_mem pv ps _ l h with h | h
    · rcases spreadEv_mem pv ls p l h with h | ⟨v, h⟩
      · exact .inl h
      · exact .inr ⟨_, v, h⟩
    · exact .inr h

theorem WFEl.apply {s : St} {x : Nat} {el : El} (h : WFEl s x el) (vs : List (String × Val)) :
    WFEl s x (el.applySpread vs) := by
  refine ⟨h.lt, h.par, fun l hl m e he => ?_, h.ents⟩
  rcases spreadEvs_mem _ _ _ l hl with hl | ⟨k, v, rfl, hv⟩
  · exact h.lis l hl m e he
  · exact absurd he (hv m e)

theorem lok_none {s : St} (h : WF P s) : LOK (fun m => s.nm ≤ m) (fun _ _ => False) s :=
  fun x el he l hl m e hm hb => absurd ((h.els x el he).lis l hl m e hm).1 (Nat.not_lt.mpr hb)

theorem kept_none {B : Nat → Prop} {s s' : St} (h : Kept B (fun _ _ => False) s s') : Un B s' := by
  rcases h with ⟨_, _, _, h, _⟩ | h
  · exact h.elim
  · exact h

theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by simp [upd]

theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by simp [upd, h]

/-- Function objects and memos after a move. -/
theorem move_keep {s s' : St} (m : Move P s s') : Keep s s' ∧ s.ne ≤ s'.ne := by
  cases m with
  | eval h ho => exact ⟨h.core.keep, Nat.le_of_eq h.core.ne.symm⟩
  | regular d hm hn ho =>
    have a := attachAll_alloc (P := P) s.ne d.events s
    have k := a.keep
    refine ⟨⟨k.nc, k.clos, k.nm, k.memo⟩, ?_⟩
    have : (attachAll P s.ne d.events s).1.ne = s.ne := by rw [a.eq]
    show s.ne ≤ (attachAll P s.ne d.events s).1.ne + 1
    omega
  | merged d hm ho =>
    have a := (mkEnts_ok (P := P) d.entries s).1
    have k := a.keep
    refine ⟨⟨k.nc, k.clos, k.nm, k.memo⟩, ?_⟩
    have : (mkEnts P d.entries s).1.ne = s.ne := by rw [a.eq]
    show s.ne ≤ (mkEnts P d.entries s).1.ne + 1
    omega
  | effect j hj ho => exact ⟨⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩, Nat.le_refl _⟩
  | job n f hf ho =>
    obtain ⟨s2, els', l, _, _, _, e, _⟩ := runEff_spec n f s ho
    rw [e]
    have k := l.toCore.keep
    exact ⟨⟨k.nc, k.clos, k.nm, k.memo⟩, Nat.le_of_eq l.ne.symm⟩
  | listen h t c lb ho => exact ⟨⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩, Nat.le_refl _⟩

theorem par_lt {d : Decl} {s : St} {p : Nat} (h : d.par s = some p) : p < s.ne := by
  unfold Decl.par at h
  cases hp : d.parent with
  | none => rw [hp] at h; cases h
  | some q =>
    rw [hp, Option.filter_some] at h
    split at h
    · rename_i hq; cases h; simpa using hq
    · cases h

/-- **The invariant holds after every move.** -/
theorem wf_move {s s' : St} (m : Move P s s') (h : WF P s) : WF P s' := by
  have ⟨k, hne⟩ := move_keep m
  have fresh : ∀ x el, s.els x = some el → x ≠ s.ne := fun x el hx => Nat.ne_of_lt (h.els x el hx).lt
  cases m with
  | eval e ho =>
    refine ⟨(e.inv h.inv).1, ?_, fun x el hx => ((h.els x el (e.core.els ▸ hx)).keep k hne), fun f x hj => ?_,
      fun f g x => by rw [e.core.effs]; exact h.uniq f g x⟩
    · have := kept_none (e.un _ _ (lok_none h) h.bound)
      unfold Bound; rw [e.core.nm]; exact this
    · rw [e.core.effs] at hj; rw [e.core.nf, e.core.els]; exact h.job f x hj
  | regular d hm hn ho =>
    have a := attachAll_alloc (P := P) s.ne d.events s
    have hels : (attachAll P s.ne d.events s).1.els = s.els := a.els
    have hnE : (attachAll P s.ne d.events s).1.ne = s.ne := by rw [a.eq]
    have hnf : (attachAll P s.ne d.events s).1.nf = s.nf := by rw [a.eq]
    refine ⟨(a.inv h.bound h.inv).congr rfl rfl rfl rfl rfl (a.inv h.bound h.inv).acc,
      (a.bound h.bound).congr rfl rfl rfl, fun x el hx => ?_, fun f x hj => ?_, fun f g x hf hg => ?_⟩
    · simp only [St.addEl, hels, hnE] at hx
      by_cases e : x = s.ne
      · subst e
        rw [upd_same] at hx; cases hx
        refine ⟨by simp [St.addEl, hnE], fun p hp => par_lt hp, fun l hl m e he => ?_, fun _ _ hm => by cases hm⟩
        obtain ⟨n, e', h', _, rfl, hk⟩ := attachAll_mem _ _ _ l hl
        have he : h' = .memo m e := he
        subst he
        cases hk with | memo _ _ _ h3 h4 => exact ⟨h3, h4.2⟩
      · rw [upd_other _ _ e] at hx
        exact (h.els x el hx).keep k hne
    · have hj : (s.effs f).job = .attrs x := by simpa [St.addEl, a.effs] using hj
      obtain ⟨h1, el, h2, h3⟩ := h.job f x hj
      refine ⟨by simpa [St.addEl, hnf] using h1, el, ?_, h3⟩
      simp only [St.addEl, hels, hnE]
      rw [upd_other _ _ (fresh x el h2)]; exact h2
    · simp only [St.addEl, a.effs] at hf hg; exact h.uniq f g x hf hg
  | merged d hm ho =>
    obtain ⟨a, hent⟩ := mkEnts_ok (P := P) d.entries s
    have hels : (mkEnts P d.entries s).1.els = s.els := a.els
    have hnE : (mkEnts P d.entries s).1.ne = s.ne := by rw [a.eq]
    have hnf : (mkEnts P d.entries s).1.nf = s.nf := by rw [a.eq]
    have noattr : ∀ f, (s.effs f).job ≠ .attrs s.ne := fun f hf => by
      obtain ⟨_, el, h2, _⟩ := h.job f _ hf
      exact fresh _ _ h2 rfl
    have hi := a.inv h.bound h.inv
    have hb := a.bound h.bound
    refine ⟨⟨hi.sver, hi.dver, hi.deps, hi.acc, fun f d' hd => ?_, hi.run⟩,
      ⟨hb.val, hb.ver, hb.deps, hb.acc, fun f d' hd => ?_⟩, fun x el hx => ?_, fun f x hj => ?_, fun f g x hf hg => ?_⟩
    · simp only [St.addEff, St.addEl] at hd
      by_cases e : f = (mkEnts P d.entries s).1.nf
      · subst e; rw [upd_same] at hd; cases hd
      · rw [upd_other _ _ e] at hd; exact hi.eff f d' hd
    · simp only [St.addEff, St.addEl] at hd
      by_cases e : f = (mkEnts P d.entries s).1.nf
      · subst e; rw [upd_same] at hd; cases hd
      · rw [upd_other _ _ e] at hd; exact hb.eff f d' hd
    · simp only [St.addEff, St.addEl, hels, hnE] at hx
      by_cases e : x = s.ne
      · subst e
        rw [upd_same] at hx; cases hx
        exact ⟨by simp [St.addEl, St.addEff, hnE], fun p hp => par_lt hp, fun l hl => (by cases hl), hent⟩
      · rw [upd_other _ _ e] at hx
        exact (h.els x el hx).keep k hne
    · simp only [St.addEff, St.addEl, hels, hnE, hnf, a.effs] at hj ⊢
      by_cases e : f = s.nf
      · subst e
        rw [upd_same] at hj; cases hj
        exact ⟨Nat.lt_succ_self _, _, upd_same _ _ _, rfl⟩
      · rw [upd_other _ _ e] at hj
        obtain ⟨h1, el, h2, h3⟩ := h.job f x hj
        exact ⟨Nat.lt_succ_of_lt h1, el, by rw [upd_other _ _ (fresh x el h2)]; exact h2, h3⟩
    · simp only [St.addEff, St.addEl, hnf, a.effs] at hf hg
      by_cases e : f = s.nf <;> by_cases e' : g = s.nf
      · rw [e, e']
      · subst e
        rw [upd_same] at hf; cases hf
        rw [upd_other _ _ e'] at hg; exact absurd hg (noattr g)
      · subst e'
        rw [upd_same] at hg; cases hg
        rw [upd_other _ _ e] at hf; exact absurd hf (noattr f)
      · rw [upd_other _ _ e] at hf; rw [upd_other _ _ e'] at hg; exact h.uniq f g x hf hg
  | effect j hj ho =>
    have hd : ∀ f, ((s.addEff j).effs f).deps = (s.effs f).deps ∨ ((s.addEff j).effs f).deps = [] := fun f => by
      by_cases e : f = s.nf
      · subst e; exact .inr (by simp [St.addEff, upd])
      · exact .inl (by simp [St.addEff, upd, e])
    have hjob : ∀ f x, ((s.addEff j).effs f).job = .attrs x → (s.effs f).job = .attrs x := fun f x hx => by
      by_cases e : f = s.nf
      · subst e; simp only [St.addEff, upd_same] at hx; exact absurd hx (hj x)
      · simpa [St.addEff, upd, e] using hx
    refine ⟨⟨h.inv.sver, h.inv.dver, h.inv.deps, h.inv.acc, fun f d hm => ?_, h.inv.run⟩,
      ⟨h.bound.val, h.bound.ver, h.bound.deps, h.bound.acc, fun f d hm => ?_⟩, fun x el hx => ⟨(h.els x el hx).lt,
      (h.els x el hx).par, (h.els x el hx).lis, (h.els x el hx).ents⟩, fun f x hx => ?_,
      fun f g x hf hg => h.uniq f g x (hjob f x hf) (hjob g x hg)⟩
    · rcases hd f with e | e
      · rw [e] at hm; exact h.inv.eff f d hm
      · rw [e] at hm; cases hm
    · rcases hd f with e | e
      · rw [e] at hm; exact h.bound.eff f d hm
      · rw [e] at hm; cases hm
    · obtain ⟨h1, h2⟩ := h.job f x (hjob f x hx)
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩
  | job n f hf ho =>
    obtain ⟨s2, els', l, _, hi, hu, e, hels⟩ := runEff_spec n f s ho
    have hi2 := hi h.inv
    have hb2 : Un (fun m => s.nm ≤ m) s2 := kept_none (hu _ _ (lok_none h) h.bound fun x el _ hx i m hm hb =>
      absurd ((h.els x el hx).ents i m hm).1 (Nat.not_lt.mpr hb))
    have hn2 : s2.nm = s.nm := l.nm
    have heff : s2.effs = s.effs := l.effs
    have hnf : s2.nf = s.nf := l.nf
    have g : Grow s s2 := (Grow.congr (s := s) (s' := s.enterE f) rfl rfl rfl rfl).trans hi2.grow
    rw [e] at k hne ⊢
    have dok : ∀ d, DOK s2 d → DOK (s.leaveE s2 f els' (isOk (runEff P n f s).2)) d := fun d hd =>
      hd.grow (Grow.congr rfl rfl rfl rfl)
    have hother : ∀ i, i ≠ f → (s.leaveE s2 f els' (isOk (runEff P n f s).2)).effs i = s.effs i :=
      fun i hi => upd_other _ _ hi
    have hself : (s.leaveE s2 f els' (isOk (runEff P n f s).2)).effs f = { (s.effs f) with deps := s2.acc, ran := true, ok := isOk (runEff P n f s).2 } := upd_same _ _ _
    have hjob : ∀ i, ((s.leaveE s2 f els' (isOk (runEff P n f s).2)).effs i).job = (s.effs i).job := fun i => by
      by_cases e' : i = f
      · subst e'; rw [hself]
      · rw [hother i e']
    -- the elements: at most the attributes of one were applied
    have hel : ∀ x el, els' x = some el → ∃ el0, s.els x = some el0 ∧ el.merges = el0.merges ∧
        (WFEl s x el0 → WFEl s x el) := fun x el hx => by
      rcases hels with ⟨e', _⟩ | ⟨y, el1, vs, _, h2, e', _⟩
      · rw [e'] at hx; exact ⟨el, hx, rfl, id⟩
      · rw [e'] at hx
        by_cases ey : x = y
        · subst ey; rw [upd_same] at hx; cases hx; exact ⟨el1, h2, rfl, fun w => w.apply vs⟩
        · rw [upd_other _ _ ey] at hx; exact ⟨el, hx, rfl, id⟩
    have hel' : ∀ x el0, s.els x = some el0 → ∃ el, els' x = some el ∧ el.merges = el0.merges := fun x el0 hx => by
      rcases hels with ⟨e', _⟩ | ⟨y, el1, vs, _, h2, e', _⟩
      · rw [e']; exact ⟨el0, hx, rfl⟩
      · rw [e']
        by_cases ey : x = y
        · subst ey; rw [h2] at hx; cases hx; exact ⟨_, upd_same _ _ _, rfl⟩
        · exact ⟨el0, by rw [upd_other _ _ ey]; exact hx, rfl⟩
    refine ⟨⟨hi2.inv.sver, hi2.inv.dver, fun i d hd => dok d (hi2.inv.deps i d hd),
      fun d hd => dok d ((h.inv.acc d hd).grow g), fun i d hd => dok d ?_, hi2.inv.run⟩,
      ⟨fun m hm => hb2.val m (hn2 ▸ hm), fun m hm => hb2.ver m (hn2 ▸ hm), fun i d hd m hm => hb2.deps i d hd m (hn2 ▸ hm),
        fun d hd m hm => h.bound.acc d hd m (hn2 ▸ hm), fun i d hd m hm => ?_⟩, fun x el hx => ?_,
      fun i x hx => ?_, fun i j x hx hy => h.uniq i j x (hjob i ▸ hx) (hjob j ▸ hy)⟩
    · by_cases e' : i = f
      · subst e'; rw [hself] at hd; exact hi2.inv.acc d hd
      · rw [hother i e'] at hd; exact (h.inv.eff i d hd).grow g
    · by_cases e' : i = f
      · subst e'; rw [hself] at hd; exact hb2.acc d hd m (hn2 ▸ hm)
      · rw [hother i e'] at hd; exact h.bound.eff i d hd m (hn2 ▸ hm)
    · obtain ⟨el0, h1, _, h3⟩ := hel x el hx
      exact (h3 (h.els x el0 h1)).keep k hne
    · obtain ⟨h1, el, h2, h3⟩ := h.job i x (hjob i ▸ hx)
      obtain ⟨el', h4, h5⟩ := hel' x el h2
      exact ⟨by show i < s2.nf; rw [hnf]; exact h1, el', h4, h5.trans h3⟩
  | @listen x el he t c lb ho =>
    have hw := h.els x el he
    refine ⟨⟨h.inv.sver, h.inv.dver, h.inv.deps, h.inv.acc, h.inv.eff, h.inv.run⟩,
      ⟨h.bound.val, h.bound.ver, h.bound.deps, h.bound.acc, h.bound.eff⟩, fun y el' hy => ?_, fun f y hy => ?_, h.uniq⟩
    · by_cases e : y = x
      · subst e
        simp only [upd_same] at hy; cases hy
        refine ⟨hw.lt, hw.par, fun l hl m e' he' => ?_, hw.ents⟩
        rcases List.mem_append.mp hl with hl | hl
        · exact hw.lis l hl m e' he'
        · cases List.mem_singleton.mp hl; cases he'
      · simp only [upd_other _ _ e] at hy
        have w := h.els y el' hy
        exact ⟨w.lt, w.par, w.lis, w.ents⟩
    · obtain ⟨h1, el', h2, h3⟩ := h.job f y hy
      by_cases e : y = x
      · subst e
        rw [he] at h2; cases h2
        exact ⟨h1, _, upd_same _ _ _, h3⟩
      · exact ⟨h1, el', by simp only [upd_other _ _ e]; exact h2, h3⟩

theorem wf_moves {s s' : St} (m : Moves P s s') (h : WF P s) : WF P s' := by
  induction m with
  | refl => exact h
  | tail _ m ih => exact wf_move m ih

theorem wf_reach {s : St} (h : Reach P s) : WF P s := wf_moves (reach_moves h) wf_init

/-- **Versions only grow** (sec-reactivity-signals): after a move each signal has the same version and value, or a
    version newer than any before. -/
theorem move_grow {s s' : St} (m : Move P s s') (h : WF P s) : Grow s s' := by
  cases m with
  | eval e ho => exact (e.inv h.inv).2
  | regular d hm hn ho =>
    exact ((attachAll_alloc (P := P) s.ne d.events s).grow h.bound).trans (Grow.congr rfl rfl rfl rfl)
  | merged d hm ho => exact ((mkEnts_ok (P := P) d.entries s).1.grow h.bound).trans (Grow.congr rfl rfl rfl rfl)
  | effect j hj ho => exact Grow.congr rfl rfl rfl rfl
  | job n f hf ho =>
    obtain ⟨s2, els', _, _, hi, _, e, _⟩ := runEff_spec n f s ho
    rw [e]
    exact (Grow.congr (s := s) (s' := s.enterE f) rfl rfl rfl rfl).trans
      ((hi h.inv).grow.trans (Grow.congr rfl rfl rfl rfl))
  | listen he t c lb ho => exact Grow.congr rfl rfl rfl rfl

/-- The number of reads of a derived that was being evaluated only grows. -/
theorem move_sr {s s' : St} (m : Move P s s') : s.sr ≤ s'.sr := by
  cases m with
  | eval e ho => exact e.core.sr
  | regular d hm hn ho =>
    have e : (attachAll P s.ne d.events s).1.sr = s.sr := by rw [(attachAll_alloc (P := P) s.ne d.events s).eq]
    exact Nat.le_of_eq e.symm
  | merged d hm ho =>
    have e : (mkEnts P d.entries s).1.sr = s.sr := by rw [(mkEnts_ok (P := P) d.entries s).1.eq]
    exact Nat.le_of_eq e.symm
  | effect j hj ho => exact Nat.le_refl _
  | job n f hf ho =>
    obtain ⟨s2, els', l, _, _, _, e, _⟩ := runEff_spec n f s ho
    rw [e]; exact l.sr
  | listen he t c lb ho => exact Nat.le_refl _

theorem moves_sr {s s' : St} (m : Moves P s s') : s.sr ≤ s'.sr := by
  induction m with
  | refl => exact Nat.le_refl _
  | tail _ m ih => exact Nat.le_trans ih (move_sr m)

/-! ## Elements after their creation -/

/-- A native listener, which `addEventListener` added. -/
def Lis.isNative (l : Lis) : Prop := l.key = "" ∧ ∃ lb, l.h = .native lb

/-- What a move keeps of an element: without a merged object, its handlers and its (empty) merged object. -/
def SameEl (el el' : El) : Prop := el'.parent = el.parent ∧ el'.merges = el.merges ∧ el'.ents = el.ents ∧
  (el.merges = false → el'.prev = el.prev ∧ ∃ ls, el'.lis = el.lis ++ ls ∧ ∀ l ∈ ls, l.isNative)

theorem SameEl.refl (el : El) : SameEl el el := ⟨rfl, rfl, rfl, fun _ => ⟨rfl, [], by simp, by simp⟩⟩

theorem SameEl.trans {a b c : El} (h : SameEl a b) (h' : SameEl b c) : SameEl a c := by
  refine ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun e => ?_⟩
  obtain ⟨p1, l1, e1, n1⟩ := h.2.2.2 e
  obtain ⟨p2, l2, e2, n2⟩ := h'.2.2.2 (h.2.1.trans e)
  refine ⟨p2.trans p1, l1 ++ l2, by rw [e2, e1, List.append_assoc], fun l hl => ?_⟩
  rcases List.mem_append.mp hl with hl | hl
  · exact n1 l hl
  · exact n2 l hl

theorem move_el {s s' : St} (m : Move P s s') (h : WF P s) {x : Nat} {el : El} (hx : s.els x = some el) :
    ∃ el', s'.els x = some el' ∧ SameEl el el' := by
  have hne : x ≠ s.ne := Nat.ne_of_lt (h.els x el hx).lt
  cases m with
  | eval e ho => exact ⟨el, by rw [e.core.els]; exact hx, SameEl.refl el⟩
  | regular d hm hn ho =>
    have a := attachAll_alloc (P := P) s.ne d.events s
    have hnE : (attachAll P s.ne d.events s).1.ne = s.ne := by rw [a.eq]
    exact ⟨el, by simp only [St.addEl, a.els, hnE]; rw [upd_other _ _ hne]; exact hx, SameEl.refl el⟩
  | merged d hm ho =>
    have a := (mkEnts_ok (P := P) d.entries s).1
    have hnE : (mkEnts P d.entries s).1.ne = s.ne := by rw [a.eq]
    exact ⟨el, by simp only [St.addEl, St.addEff, a.els, hnE]; rw [upd_other _ _ hne]; exact hx, SameEl.refl el⟩
  | effect j hj ho => exact ⟨el, hx, SameEl.refl el⟩
  | job n f hf ho =>
    obtain ⟨s2, els', _, _, _, _, e, hels⟩ := runEff_spec n f s ho
    rw [e]
    rcases hels with ⟨e', _⟩ | ⟨y, el1, vs, hj, h2, e', _⟩
    · exact ⟨el, by show els' x = _; rw [e']; exact hx, SameEl.refl el⟩
    · by_cases ey : x = y
      · subst ey
        rw [h2] at hx; cases hx
        obtain ⟨_, el2, h3, h4⟩ := h.job f x hj
        rw [h2] at h3; cases h3
        exact ⟨El.applySpread _ vs, by show els' x = _; rw [e', upd_same], rfl, rfl, rfl, fun h5 => by rw [h4] at h5; cases h5⟩
      · exact ⟨el, by show els' x = _; rw [e', upd_other _ _ ey]; exact hx, SameEl.refl el⟩
  | @listen y el1 he t c lb ho =>
    by_cases ey : x = y
    · subst ey
      rw [he] at hx; cases hx
      refine ⟨_, upd_same _ _ _, rfl, rfl, rfl, fun _ => ⟨rfl, _, rfl, fun l hl => ?_⟩⟩
      cases List.mem_singleton.mp hl; exact ⟨rfl, lb, rfl⟩
    · exact ⟨el, by simp only [upd_other _ _ ey]; exact hx, SameEl.refl el⟩

theorem moves_el {s s' : St} (m : Moves P s s') (h : WF P s) {x : Nat} {el : El} (hx : s.els x = some el) :
    ∃ el', s'.els x = some el' ∧ SameEl el el' := by
  induction m with
  | refl => exact ⟨el, hx, SameEl.refl el⟩
  | tail m1 m ih =>
    obtain ⟨el1, h1, h2⟩ := ih
    obtain ⟨el2, h3, h4⟩ := move_el m (wf_moves m1 h) h1
    exact ⟨el2, h3, h2.trans h4⟩

theorem moves_keep {s s' : St} (m : Moves P s s') : Keep s s' ∧ s.ne ≤ s'.ne := by
  induction m with
  | refl => exact ⟨Keep.refl s, Nat.le_refl _⟩
  | tail _ m ih => exact ⟨ih.1.trans (move_keep m).1, Nat.le_trans ih.2 (move_keep m).2⟩

/-- The element `x`, whose attributes are not applied as a merged object, has exactly one listener for its event
    attribute `name`, whose function `h` is the one that CreateHandlerFunction (sec-createhandlerfunction) gives
    for the handler expression `e`. -/
def Listens (P : Pr) (s : St) (x : Nat) (name : String) (e : Ex) (h : HFn) : Prop :=
  ∃ el, s.els x = some el ∧ el.merges = false ∧ el.lis.filter (·.key == name) = [lisOf name h] ∧
    HOK P s x name e h

theorem evKey_ne {name : String} (h : evKey name = true) : name ≠ "" := by
  intro e; subst e; revert h; decide

theorem event_key {d : Decl} {p : String × Ex} (h : p ∈ d.events) : evKey p.1 = true := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  unfold Item.event at hi
  split at hi
  · split at hi
    · rename_i hk; cases hi; exact hk
    · cases hi
  · cases hi

/-- **An event attribute gets its handler function when the element is created**
    (sec-attaching-event-attributes). -/
theorem listens_create {s : St} (n : Nat) (d : Decl) (hm : d.merges = false) (hn : (d.events.map (·.1)).Nodup)
    {name : String} {e : Ex} (he : (name, e) ∈ d.events) :
    ∃ h, Listens P (step P n s (.create d)) s.ne name e h ∧ h.newIn s := by
  obtain ⟨h, h1, h2, h3⟩ := attachAll_filter (P := P) s.ne name e d.events s hn he
  have a := attachAll_alloc (P := P) s.ne d.events s
  have hnE : (attachAll P s.ne d.events s).1.ne = s.ne := by rw [a.eq]
  refine ⟨h, ⟨⟨d.par s, false, [], (attachAll P s.ne d.events s).2, [], ElS.init⟩, ?_, rfl, h1, ?_⟩, h3⟩
  · simp [step, create, hm, hn, St.addEl, hnE, upd]
  · simp only [step, create, hm, hn, Bool.false_eq_true, ↓reduceIte]
    refine HOK.keep (s := (attachAll P s.ne d.events s).1) ?_ h2
    exact ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **The handler function is created once**: the element has the same one after every move. -/
theorem listens_moves {s s' : St} (m : Moves P s s') (h : WF P s) {x : Nat} {name : String} {e : Ex} {f : HFn}
    (hne : name ≠ "") (hl : Listens P s x name e f) : Listens P s' x name e f := by
  obtain ⟨el, h1, h2, h3, h4⟩ := hl
  obtain ⟨el', h5, _, h6, _, h7⟩ := moves_el m h h1
  obtain ⟨_, ls, h8, h9⟩ := h7 h2
  refine ⟨el', h5, h6.trans h2, ?_, h4.keep (moves_keep m).1⟩
  have : ls.filter (·.key == name) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl hk
    exact hne ((by simpa using hk : l.key = name).symm.trans (h9 l hl).1)
  rw [h8, List.filter_append, h3, this]; rfl

/-! ## When a memo is evaluated -/

theorem kept_log {B : Nat → Prop} {i x : Nat} {name : String} {s s' : St} (c : Core P s s')
    (h : Kept B (fun y k => y = x ∧ k = name) s s') (hB : B = (· = i)) :
    ∃ lg, s'.log = s.log ++ lg ∧ (Obs.run x name ∈ lg ∨ Un (· = i) s') := by
  subst hB
  rcases h with ⟨y, k, lg, ⟨rfl, rfl⟩, e, hm⟩ | h
  · exact ⟨lg, e, .inl hm⟩
  · obtain ⟨lg, e, _⟩ := c.log; exact ⟨lg, e, .inr h⟩

theorem move_un {s s' : St} (m : Move P s s') (w : WF P s) {i x : Nat} {name : String}
    (ho : (s.ders (.memo i)).owner = some (x, name)) (hu : Un (· = i) s) :
    ∃ lg, s'.log = s.log ++ lg ∧ (Obs.run x name ∈ lg ∨ Un (· = i) s') := by
  have hlok : LOK (· = i) (fun y k => y = x ∧ k = name) s := fun y el hy l hl m e he hm => by
    subst hm
    have := ((w.els y el hy).lis l hl _ e he).2
    rw [ho] at this; cases this; exact ⟨rfl, rfl⟩
  cases m with
  | eval e ho => exact kept_log e.core (e.un _ _ hlok hu) rfl
  | regular d hm hn ho =>
    have a := attachAll_alloc (P := P) s.ne d.events s
    have : (attachAll P s.ne d.events s).1.log = s.log := by rw [a.eq]
    exact ⟨[], by simpa [St.addEl] using this, .inr ((a.un hu).congr rfl rfl rfl)⟩
  | merged d hm ho =>
    have a := (mkEnts_ok (P := P) d.entries s).1
    have : (mkEnts P d.entries s).1.log = s.log := by rw [a.eq]
    refine ⟨[], by simpa [St.addEl, St.addEff] using this, .inr ?_⟩
    have h1 := a.un hu
    refine ⟨h1.val, h1.ver, h1.deps, h1.acc, fun f d' hd => ?_⟩
    simp only [St.addEff, St.addEl] at hd
    by_cases e : f = (mkEnts P d.entries s).1.nf
    · subst e; rw [upd_same] at hd; cases hd
    · rw [upd_other _ _ e] at hd; exact h1.eff f d' hd
  | effect j hj ho =>
    refine ⟨[], by simp [St.addEff], .inr ⟨hu.val, hu.ver, hu.deps, hu.acc, fun f d' hd => ?_⟩⟩
    simp only [St.addEff] at hd
    by_cases e : f = s.nf
    · subst e; rw [upd_same] at hd; cases hd
    · rw [upd_other _ _ e] at hd; exact hu.eff f d' hd
  | job n f hf hof =>
    obtain ⟨s2, els', l, _, _, hk, e, _⟩ := runEff_spec n f s hof
    have h1 := hk _ _ hlok hu fun y el _ hy k m hm hb => by
      subst hb
      have := ((w.els y el hy).ents k _ hm).2
      rw [ho] at this; cases this
    obtain ⟨lg, e1, h2⟩ := kept_log l.toCore h1 rfl
    rw [e]
    refine ⟨lg, e1, h2.imp id fun h2 => ⟨h2.val, h2.ver, h2.deps, hu.acc, fun g d hd => ?_⟩⟩
    by_cases e' : g = f
    · subst e'
      have : ((s.leaveE s2 g els' (isOk (runEff P n g s).2)).effs g).deps = s2.acc := by simp [St.leaveE, upd]
      rw [this] at hd; exact h2.acc d hd
    · have : (s.leaveE s2 f els' (isOk (runEff P n f s).2)).effs g = s.effs g := upd_other _ _ e'
      rw [this] at hd; exact hu.eff g d hd
  | listen he t c lb ho => exact ⟨[], by simp, .inr ⟨hu.val, hu.ver, hu.deps, hu.acc, hu.eff⟩⟩

theorem move_log {s s' : St} (m : Move P s s') : ∃ lg, s'.log = s.log ++ lg := by
  cases m with
  | eval h ho => exact ⟨h.core.log.choose, h.core.log.choose_spec.1⟩
  | regular d hm hn ho =>
    have a := attachAll_alloc (P := P) s.ne d.events s
    exact ⟨[], by simp only [St.addEl, List.append_nil]; rw [a.eq]⟩
  | merged d hm ho =>
    have a := (mkEnts_ok (P := P) d.entries s).1
    exact ⟨[], by simp only [St.addEl, St.addEff, List.append_nil]; rw [a.eq]⟩
  | effect j hj ho => exact ⟨[], by simp [St.addEff]⟩
  | job n f hf hof =>
    obtain ⟨s2, els', l, _, _, _, e, _⟩ := runEff_spec n f s hof
    obtain ⟨lg, e1, _⟩ := l.log
    exact ⟨lg, by rw [e]; exact e1⟩
  | listen he t c lb ho => exact ⟨[], by simp⟩

/-- The function objects and the log of an earlier state. -/
theorem move_past {s s' : St} (m : Move P s s') : Past s s' :=
  ⟨(move_keep m).1.nc, (move_keep m).1.clos, move_log m⟩

theorem moves_log {s s' : St} (m : Moves P s s') : ∃ lg, s'.log = s.log ++ lg := by
  induction m with
  | refl => exact ⟨[], by simp⟩
  | tail _ m ih =>
    obtain ⟨lg, e⟩ := ih
    obtain ⟨lg', e'⟩ := move_log m
    exact ⟨lg ++ lg', by rw [e', e, List.append_assoc]⟩

/-- The memo of the handler function of the attribute `name` of the element `x` stays untouched until the
    handler function runs. -/
theorem moves_un {s s' : St} (m : Moves P s s') (h : WF P s) {i x : Nat} {name : String} (hi : i < s.nm)
    (ho : (s.ders (.memo i)).owner = some (x, name)) (hu : Un (· = i) s) :
    ∃ lg, s'.log = s.log ++ lg ∧ (Obs.run x name ∈ lg ∨ Un (· = i) s') := by
  induction m with
  | refl => exact ⟨[], by simp, .inr hu⟩
  | @tail s1 _ m1 m ih =>
    obtain ⟨lg, e1, h1⟩ := ih
    rcases h1 with h1 | h1
    · obtain ⟨lg', e2⟩ := moves_log (Moves.one m)
      exact ⟨lg ++ lg', by rw [e2, e1, List.append_assoc], .inl (List.mem_append_left _ h1)⟩
    · obtain ⟨lg', e2, h2⟩ := move_un m (wf_moves m1 h) (((moves_keep m1).1.memo i hi).2.trans ho) h1
      exact ⟨lg ++ lg', by rw [e2, e1, List.append_assoc], h2.imp (List.mem_append_right _) id⟩

/-! ## Warnings in production mode -/

/-- No warning `event_handler_invalid` in the log. -/
def NoWarn (s : St) : Prop := ∀ x k, Obs.warn x k ∉ s.log

theorem noWarn_core {s s' : St} (hd : P.dev = false) (c : Core P s s') (h : NoWarn s) : NoWarn s' := by
  obtain ⟨l, e, w⟩ := c.log
  intro x k hm
  rw [e] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h x k hm
  · exact w hd x k hm

theorem noWarn_moves (hd : P.dev = false) {s s' : St} (m : Moves P s s') (h : NoWarn s) : NoWarn s' := by
  induction m with
  | refl => exact h
  | @tail s _ _ m ih =>
    cases m with
    | eval e ho => exact noWarn_core hd e.core ih
    | regular d hm hn ho =>
      have a := attachAll_alloc (P := P) s.ne d.events s
      have : (attachAll P s.ne d.events s).1.log = s.log := by rw [a.eq]
      intro x k hx; exact ih x k (this ▸ hx)
    | merged d hm ho =>
      have a := (mkEnts_ok (P := P) d.entries s).1
      have : (mkEnts P d.entries s).1.log = s.log := by rw [a.eq]
      intro x k hx; exact ih x k (this ▸ hx)
    | effect j hj ho => exact ih
    | job n f hf ho =>
      obtain ⟨s2, els', l, _, _, _, e, _⟩ := runEff_spec n f s ho
      have := noWarn_core hd l.toCore (s := s.enterE f) ih
      intro x k hx; rw [e] at hx; exact this x k hx
    | listen he t c lb ho => exact ih

end SvelteRender.Pkg12Events04
