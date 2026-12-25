/-
  Annex D.9 (SvelteAsync), work package 08-async-05: the invariants of the aborted signals
  (sec-getabortsignal, async.abort.rerun, async.abort.fork-speculative, async.abort.fork-commit). In every
  state between two operations of the machine:

  * an evaluation whose signal is aborted is over: no open batch, no fork and no content that does not
    show yet has it as its run, and its identity is not given again (`Dd`);
  * an evaluation that requested its signal and that is over has it aborted, unless it is the committed
    evaluation of its expression (`force_*`);
  * the committed evaluation of an expression is aborted exactly when an open batch has a run of the
    expression (`ExI`, `cl_mark`).
-/
import SvelteAsync.Pkg08Async05

namespace SvelteAsync.Full.Pkg08Async05

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)
open SvelteAsync.Full.Pkg08Async03
open SvelteAsync.Full.Conn (DSig openId Cmtd)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## An evaluation that is over -/

/-- The evaluation `x` is over (async.abort.rerun): it is a run of no open batch, of no fork and of no
  content that does not show yet, and no new run gets its identity. -/
structure Dd (s : Pkg08Async03.FSt V) (x : Rid) : Prop where
  live : NotLive s.st x ∧ Fresh s.st x
  fk : ∀ f ∈ s.forks, ∀ r ∈ f.runs, r.rid ≠ x
  fkseq : ∀ f ∈ s.forks, f.id = x.bid → x.seq < f.nseq

/-- The signal of `x` is aborted in the state `s`, `cm` being the replaced committed evaluations
  (sec-getabortsignal; `Ab`). -/
def AbS (s : Pkg08Async03.FSt V) (cm : List Rid) (x : Rid) : Prop := Ev.abort x ∈ s.st.log ∨ x ∈ s.flog ∨ x ∈ cm

/-- The invariant of the aborted signals (async.abort.rerun): the identities of runs (`AInv`), every
  aborted evaluation is over, and only content that shows has committed evaluations. -/
structure BI (P : Comp V) (s : Pkg08Async03.FSt V) (cm : List Rid) : Prop where
  ainv : AInv s.st
  dd : ∀ x, AbS s cm x → Dd s x
  sh : ∀ j c, s.st.shown j = some c → P.A.pb j ∈ s.st.rev

/-- What the operations need of the state: the invariants of `Pkg08Async03Inv.lean` without validity. -/
structure Raw (P : Comp V) (s : Pkg08Async03.FSt V) : Prop where
  inv : Inv6 P.A s.st
  fk : ∀ f ∈ s.forks, FkInv P.A s.st f
  nd : (s.forks.map (·.id)).Nodup

theorem raw_of {P : Comp V} {s : Pkg08Async03.FSt V} (i : FInv P s) : Raw P s := ⟨i.inv, fun f hf => (i.forks f hf).1, i.fnd⟩

theorem fpre_raw {P : Comp V} {s : Pkg08Async03.FSt V} (i : FInv P s) (e : FEvent V) : Raw P (fpre P s e) := by
  obtain ⟨h1, h2, h3⟩ := fpre_inv i e
  exact ⟨h1, h2, h3⟩

/-- The id of the batch of a run that is not one of a fork: no fork has it (sec-async-fork). -/
def Old (st : St V) (x : Rid) : Prop := x.bid = 0 ∨ Cmtd st x.bid ∨ ∃ b ∈ st.bs, x.bid ∈ b.ids

theorem old_ne {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) {x : Rid} (h : Old s.st x) {f : Batch V} (hf : f ∈ s.forks) :
    f.id ≠ x.bid := by
  intro he
  have k := i.fk f hf
  rcases h with h | h | ⟨b, hb, h⟩
  · have := k.pos; omega
  · exact k.cmt (he ▸ h)
  · exact k.open' b hb (he ▸ h)

theorem dd_old {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) {x : Rid} (h : Old s.st x) (hl : NotLive s.st x ∧ Fresh s.st x) :
    Dd s x :=
  ⟨hl, fun f hf r hr he => old_ne i h hf (by rw [← he, ((i.fk f hf).own r hr).1]), fun _ hf he => absurd he (old_ne i h hf)⟩

theorem old_shown {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) {j : Nat} {c : Shown V} (h : s.st.shown j = some c) :
    Old s.st c.rid := by
  rcases i.inv.ci.shownC j c h with h | h
  · exact .inl h
  · exact .inr (.inl h)

theorem old_run {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) {b : Batch V} (hb : b ∈ s.st.bs) {r : Run V} (hr : r ∈ b.runs) :
    Old s.st r.rid := .inr (.inr ⟨b, hb, i.inv.ci.own b hb r hr⟩)

theorem old_held {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) {r : Run V} (hr : r ∈ s.st.held) :
    Old s.st r.rid := .inl (i.inv.ci.held r hr)

/-- The committed evaluations are over. -/
theorem dd_shown {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) (I : AInv s.st) {j : Nat} {c : Shown V}
    (h : s.st.shown j = some c) : Dd s c.rid := dd_old i (old_shown i h) (I.shown j c h)

theorem mem_mark {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} {x : Rid} :
    x ∈ (mark P s cm).cm ↔ x ∈ cm ∨ x ∈ cmNow P.A s.st := by
  simp only [mark, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · by_cases hc : x ∈ cm
      · exact .inl hc
      · exact .inr ⟨h, hc⟩

theorem mem_cmNow {A : App V} {st : St V} {x : Rid} : x ∈ cmNow A st ↔
    ∃ j < A.nA, A.sig j = true ∧ (∃ b ∈ st.bs, startedIn b.runs j = true) ∧ ∃ c, st.shown j = some c ∧ c.rid = x := by
  unfold cmNow
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.any_eq_true] at hc
      cases hs : st.shown j with
      | none => rw [hs] at h; cases h
      | some c => rw [hs] at h; cases h; exact ⟨j, hj, hc.1, hc.2, c, hs, rfl⟩
    · cases h
  · rintro ⟨j, hj, h1, h2, c, h3, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [ite_eq_left (by simp only [Bool.and_eq_true, List.any_eq_true]; exact ⟨h1, h2⟩), h3]; rfl

theorem bi_mark {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : Raw P s) (h : BI P s cm) : BI P (mark P s cm).s (mark P s cm).cm := by
  refine ⟨h.ainv, fun x hx => ?_, h.sh⟩
  rcases hx with hx | hx | hx
  · exact h.dd x (.inl hx)
  · exact h.dd x (.inr (.inl hx))
  · rcases mem_mark.1 hx with hx | hx
    · exact h.dd x (.inr (.inr hx))
    · obtain ⟨j, _, _, _, c, hc, rfl⟩ := mem_cmNow.1 hx
      exact dd_shown i h.ainv hc

/-! ### Validation -/

/-- What the validation of a fork does to the identities of its runs. -/
theorem rb_fork {P : Comp V} {st : St V} {f : Batch V} (k : FkInv P.A st f) : RB P.A st f P.A.nA (revalB P.A st f) :=
  revalB_rbA P.A st f k.nd (fun r hr _ => (k.own r hr).2)

theorem follow_mem {P : Comp V} {s : Pkg08Async03.FSt V} {st' : St V} {f : Batch V} :
    f ∈ (follow P s st').forks ↔ ∃ g ∈ s.forks, (revalB P.A st' g).1 = f := by
  rw [follow_forks, List.mem_map]

theorem mem_follow_flog {P : Comp V} {s : Pkg08Async03.FSt V} {st' : St V} {x : Rid} :
    x ∈ (follow P s st').flog ↔ x ∈ s.flog ∨ ∃ f ∈ s.forks, x.bid = f.id ∧ Ev.abort x ∈ (revalB P.A st' f).2 := by
  simp only [follow, List.mem_append, List.map_map, List.mem_flatten, List.mem_map, Function.comp_apply]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨l, ⟨f, hf, rfl⟩, hx⟩
    simp only [forkAborts, List.mem_filterMap] at hx
    obtain ⟨e, he, hx⟩ := hx
    cases e with
    | abort r =>
      simp only at hx
      split at hx
      · rename_i hb; cases hx; exact ⟨f, hf, hb, he⟩
      · cases hx
    | _ => cases hx
  · rintro ⟨f, hf, hb, he⟩
    refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
    simp only [forkAborts, List.mem_filterMap]
    exact ⟨_, he, by simp [hb]⟩

/-- An evaluation that is over stays so through validation. -/
theorem dd_follow {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) (I : AInv s.st) {st' : St V} (hst : st' = revalAll P.A s.st)
    {x : Rid} (h : Dd s x) (hk : ∀ f ∈ s.forks, FkInv P.A st' f) : Dd (follow P s st') x := by
  refine ⟨?_, fun f hf r hr he => ?_, fun f hf he => ?_⟩
  · change NotLive st' x ∧ Fresh st' x
    rw [hst]; exact persist_revalAll i.inv.base I h.live
  · obtain ⟨g, hg, rfl⟩ := follow_mem.1 hf
    rcases (rb_fork (hk g hg)).runs r hr with h1 | ⟨h1, h2, _⟩
    · exact h.fk g hg r h1 he
    · have := h.fkseq g hg (by rw [← he, h1])
      rw [← he] at this; omega
  · obtain ⟨g, hg, rfl⟩ := follow_mem.1 hf
    have h1 := (rb_fork (hk g hg)).id
    have h2 := (rb_fork (hk g hg)).nseq
    have := h.fkseq g hg (by rw [← he, h1])
    omega

/-- The events of a log after validation. -/
theorem log_follow {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) (I : AInv s.st) {x : Rid}
    (h : Ev.abort x ∈ (revalAll P.A s.st).log) :
    Ev.abort x ∈ s.st.log ∨ (∃ b ∈ s.st.bs, Ev.abort x ∈ (revalB P.A s.st b).2) ∨
      ∃ r ∈ s.st.held, r.rid = x ∧ r ∉ (revalAll P.A s.st).held := by
  rw [Full.revalAll_log] at h
  simp only [List.mem_append, List.mem_flatten, List.mem_map] at h
  rcases h with (h | ⟨l, ⟨p, ⟨b, hb, rfl⟩, rfl⟩, h⟩) | h
  · exact .inl h
  · exact .inr (.inl ⟨b, hb, h⟩)
  · rcases (rh_of i.inv.base I).evs _ h with ⟨y, he, r, hr, h1, h2⟩ | ⟨y, he⟩
    · cases he; exact .inr (.inr ⟨r, hr, h1, h2⟩)
    · cases he

theorem bi_follow {P : Comp V} (hP : P.WF) {s : Pkg08Async03.FSt V} {cm : List Rid} (i : Raw P s) (h : BI P s cm) :
    BI P (follow P s (revalAll P.A s.st)) cm := by
  have hB := i.inv.base
  have I' : AInv (revalAll P.A s.st) := ainv_revalAll hB h.ainv
  have hsub := sub_revalAll P.A s.st
  have hk : ∀ f ∈ s.forks, FkInv P.A (revalAll P.A s.st) f := fun f hf => fk_sub (i.fk f hf) hsub (fun _ h => h)
  have i0 : Raw P { s with st := revalAll P.A s.st } := ⟨inv6_revalAll hP.app i.inv, hk, i.nd⟩
  -- a run that validation replaces is over
  refine ⟨I', fun x hx => ?_, h.sh⟩
  have hlog : Ev.abort x ∈ s.st.log → Dd (follow P s (revalAll P.A s.st)) x :=
    fun h1 => dd_follow i h.ainv rfl (h.dd x (.inl h1)) hk
  -- an old identity is one of no fork
  have hold : Old s.st x → NotLive (revalAll P.A s.st) x ∧ Fresh (revalAll P.A s.st) x → Dd (follow P s (revalAll P.A s.st)) x := by
    intro ho hl
    refine ⟨hl, fun f hf r hr he => ?_, fun f hf he => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := follow_mem.1 hf
      have := ((fk_revalB hP.app i0.inv.base (hk g hg)).own r hr).1
      rw [(rb_fork (hk g hg)).id] at this
      exact old_ne i ho hg (by rw [← he, this])
    · obtain ⟨g, hg, rfl⟩ := follow_mem.1 hf
      rw [(rb_fork (hk g hg)).id] at he
      exact absurd he (old_ne i ho hg)
  rcases hx with hx | hx | hx
  · change Ev.abort x ∈ (revalAll P.A s.st).log at hx
    have hl := I'.dead x hx
    rcases log_follow i h.ainv hx with h1 | ⟨b, hb, h1⟩ | ⟨r, hr, rfl, _⟩
    · exact hlog h1
    · obtain ⟨y, he, h2⟩ := (rb_of hB h.ainv hb).evs _ h1
      cases he
      rcases h2 with ⟨r, hr, rfl, _⟩ | ⟨j, c, hc, rfl⟩
      · exact hold (old_run i hb hr) hl
      · exact hold (old_shown i hc) hl
    · exact hold (old_held i hr) hl
  · rcases mem_follow_flog.1 hx with h1 | ⟨f, hf, hb, h1⟩
    · exact dd_follow i h.ainv rfl (h.dd x (.inr (.inl h1))) hk
    · obtain ⟨y, he, h2⟩ := (rb_fork (hk f hf)).evs _ h1
      cases he
      rcases h2 with ⟨r, hr, rfl, hn⟩ | ⟨j, c, hc, rfl⟩
      · have hown := (i.fk f hf).own r hr
        have hlt := (i.fk f hf).lt
        have hpos := (i.fk f hf).pos
        have R := rb_fork (hk f hf)
        refine ⟨⟨⟨fun b hb' r' hr' he' => ?_, fun r' hr' he' => ?_⟩, fun h0 => ?_, fun _ => ⟨?_, fun b hb' he' => ?_⟩⟩,
          fun g hg r' hr' he' => ?_, fun g hg he' => ?_⟩
        · have h3 := i0.inv.ci.own b hb' r' hr'
          rw [he', hown.1] at h3
          exact (hk f hf).open' b hb' h3
        · have h3 := i0.inv.ci.held r' hr'
          rw [he', hown.1] at h3; omega
        · omega
        · rw [hown.1]; exact hlt
        · have h3 := i0.inv.si.own b hb'
          rw [he', hown.1] at h3
          exact absurd h3 ((hk f hf).open' b hb')
        · obtain ⟨g0, hg0, rfl⟩ := follow_mem.1 hg
          have h3 := ((fk_revalB hP.app i0.inv.base (hk g0 hg0)).own r' hr').1
          rw [(rb_fork (hk g0 hg0)).id, he', hown.1] at h3
          by_cases hgf : g0 = f
          · subst hgf
            rcases R.runs r' hr' with h4 | ⟨_, h4, _⟩
            · exact hn (eq_of_rid (i.fk g0 hf).nd h4 hr he' ▸ hr')
            · rw [he'] at h4; omega
          · exact hgf (eq_of_id i.nd hg0 hf h3.symm)
        · obtain ⟨g0, hg0, rfl⟩ := follow_mem.1 hg
          rw [(rb_fork (hk g0 hg0)).id, hown.1] at he'
          have : g0 = f := eq_of_id i.nd hg0 hf he'
          subst this
          have := (rb_fork (hk g0 hg0)).nseq; omega
      · exfalso
        exact old_ne i (old_shown i hc) hf hb.symm
  · exact dd_follow i h.ainv rfl (h.dd x (.inr (.inr hx))) hk

/-! ### Operations and inputs -/

/-- An evaluation that is over stays so when the runs of the new state are, up to their outcomes, runs of
  the old one, and new batches are later. -/
theorem dd_mono {s s' : Pkg08Async03.FSt V} (hck : 0 < s.st.clock)
    (hb : ∀ b' ∈ s'.st.bs, ∀ r ∈ b'.runs, ∃ b, Live s b ∧ ∃ r0 ∈ b.runs, r0.rid = r.rid)
    (hh : ∀ r ∈ s'.st.held, ∃ r0 ∈ s.st.held, r0.rid = r.rid) (hseq : s'.st.hseq = s.st.hseq) (hclk : s.st.clock ≤ s'.st.clock)
    (hn : ∀ b' ∈ s'.st.bs, (∃ b, Live s b ∧ b.id = b'.id ∧ b.nseq = b'.nseq) ∨ s.st.clock ≤ b'.id)
    (hf : ∀ f' ∈ s'.forks, ∀ r ∈ f'.runs, ∃ f ∈ s.forks, ∃ r0 ∈ f.runs, r0.rid = r.rid)
    (hfn : ∀ f' ∈ s'.forks, (∃ f ∈ s.forks, f.id = f'.id ∧ f.nseq = f'.nseq) ∨ s.st.clock ≤ f'.id)
    {x : Rid} (h : Dd s x) : Dd s' x := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
  have hlt : x.bid < s.st.clock := by
    by_cases h0 : x.bid = 0
    · omega
    · exact (h4 h0).1
  have hseqb : ∀ b, Live s b → b.id = x.bid → x.bid ≠ 0 → x.seq < b.nseq := by
    intro b hl he h0
    rcases hl with hl | hl
    · exact (h4 h0).2 b hl he
    · exact h6 b hl he
  refine ⟨⟨⟨fun b' hb' r hr he => ?_, fun r hr he => ?_⟩, fun h0 => hseq ▸ h3 h0, fun h0 => ⟨Nat.lt_of_lt_of_le hlt hclk, fun b' hb' he => ?_⟩⟩,
    fun f' hf' r hr he => ?_, fun f' hf' he => ?_⟩
  · obtain ⟨b, hl, r0, hr0, hre⟩ := hb b' hb' r hr
    rcases hl with hl | hl
    · exact h1 b hl r0 hr0 (hre.trans he)
    · exact h5 b hl r0 hr0 (hre.trans he)
  · obtain ⟨r0, hr0, hre⟩ := hh r hr
    exact h2 r0 hr0 (hre.trans he)
  · rcases hn b' hb' with ⟨b, hl, hi, hs⟩ | hl
    · rw [← hs]; exact hseqb b hl (hi.trans he) h0
    · omega
  · obtain ⟨f, hfm, r0, hr0, hre⟩ := hf f' hf' r hr
    exact h5 f hfm r0 hr0 (hre.trans he)
  · rcases hfn f' hf' with ⟨f, hfm, hi, hs⟩ | hl
    · rw [← hs]; exact h6 f hfm (hi.trans he)
    · omega

/-- `dd_mono` for an operation that leaves the forks as they are. -/
theorem dd_op {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) {s0 : St V} (o : Op P.A s.st s0) {x : Rid} (h : Dd s x) :
    Dd { s with st := s0 } x := by
  have hck := i.inv.base.clock
  cases o with
  | @merge a c ha hc he =>
    refine dd_mono (s' := { s with st := mergeSt P.A s.st a c }) hck (fun b' hb' r hr => ?_) (fun r hr => ⟨r, hr, rfl⟩) rfl (Nat.le_refl _) (fun b' hb' => ?_)
      (fun f hf r hr => ⟨f, hf, r, hr, rfl⟩) (fun f hf => .inl ⟨f, hf, rfl, rfl⟩) h
    · obtain ⟨_, y, hy, hry, _⟩ := mergeSt_origin ha hc hb' hr
      exact ⟨y, .inl hy, r, hry, rfl⟩
    · obtain ⟨y, hy, h1, h2⟩ := mergeSt_ids ha hb'
      exact .inl ⟨y, .inl hy, h1, h2⟩
  | @commit c hc _ _ =>
    exact dd_mono (s' := { s with st := commitB s.st c }) hck (fun b' hb' r hr => ⟨b', .inl (mem_commitB.1 hb').1, r, hr, rfl⟩) (fun r hr => ⟨r, hr, rfl⟩) rfl
      (Nat.le_refl _) (fun b' hb' => .inl ⟨b', .inl (mem_commitB.1 hb').1, rfl, rfl⟩)
      (fun f hf r hr => ⟨f, hf, r, hr, rfl⟩) (fun f hf => .inl ⟨f, hf, rfl, rfl⟩) h
  | @reveal B _ =>
    exact dd_mono (s' := { s with st := revealB P.A s.st B }) hck (fun b' hb' r hr => ⟨b', .inl hb', r, hr, rfl⟩) (fun r hr => ⟨r, (List.mem_filter.1 hr).1, rfl⟩) rfl
      (Nat.le_refl _) (fun b' hb' => .inl ⟨b', .inl hb', rfl, rfl⟩)
      (fun f hf r hr => ⟨f, hf, r, hr, rfl⟩) (fun f hf => .inl ⟨f, hf, rfl, rfl⟩) h

theorem ainv_op {A : App V} {st s0 : St V} (i : Inv6 A st) (I : AInv st) (o : Op A st s0) : AInv s0 := by
  cases o with
  | merge ha hc he => exact ainv_mergeSt i.base I ha hc (Nat.ne_of_lt (earlier_iff.1 he).1)
  | commit hc _ _ => exact ainv_commitB I hc
  | reveal _ => exact ainv_revealB i.base I _

/-- The abort events that an operation adds: those of the runs that a merge drops (sec-mergebatch step 2). -/
theorem log_op {A : App V} {st s0 : St V} (o : Op A st s0) {x : Rid} (h : Ev.abort x ∈ s0.log) :
    Ev.abort x ∈ st.log ∨ ∃ a c, a ∈ st.bs ∧ c ∈ st.bs ∧ earlier c a = true ∧ s0 = mergeSt A st a c ∧ ∃ r ∈ dropped A a c, r.rid = x := by
  cases o with
  | @merge a c ha hc he =>
    simp only [mergeSt, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨r, hr, h⟩
    · exact .inl h
    · cases h; exact .inr ⟨a, c, ha, hc, he, rfl, r, hr, rfl⟩
  | commit _ _ _ =>
    simp only [commitB, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact .inl h
    · cases h
  | reveal _ =>
    simp only [revealB, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact .inl h
    · cases h

theorem commitShown_cases {st : St V} {c : Batch V} {j : Nat} {y : Shown V} (h : commitShown st c j = some y) :
    st.shown j = some y ∨ ∃ r, ownRun c.runs j = some r ∧ r.out = some y.val ∧ y.rid = r.rid := by
  unfold commitShown at h
  split at h
  · rename_i r hr
    split at h
    · rename_i v hv; cases h; exact .inr ⟨r, hr, hv, rfl⟩
    · exact .inl h
  · exact .inl h

theorem revealShown_cases {A : App V} {st : St V} {B j : Nat} {y : Shown V} (h : revealShown A st B j = some y) :
    st.shown j = some y ∨ (A.pb j = B ∧ ∃ r, ownRun st.held j = some r ∧ r.out = some y.val ∧ y.rid = r.rid) := by
  unfold revealShown at h
  split at h
  · rename_i hB
    split at h
    · rename_i r hr
      split at h
      · rename_i v hv; cases h; exact .inr ⟨hB, r, hr, hv, rfl⟩
      · exact .inl h
    · exact .inl h
  · exact .inl h

theorem sh_op {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) {s0 : St V} (o : Op P.A s.st s0)
    (h : ∀ j c, s.st.shown j = some c → P.A.pb j ∈ s.st.rev) : ∀ j c, s0.shown j = some c → P.A.pb j ∈ s0.rev := by
  intro j c hc
  cases o with
  | merge _ _ _ => exact h j c hc
  | @commit b hb _ _ =>
    rcases commitShown_cases hc with h1 | ⟨r, hr, _, _⟩
    · exact h j c h1
    · obtain ⟨h1, h2⟩ := ownRun_mem hr
      exact h2 ▸ (i.inv.base.act b hb r h1).2
  | @reveal B _ =>
    rcases revealShown_cases hc with h1 | ⟨h1, _⟩
    · exact List.mem_cons_of_mem _ (h j c h1)
    · exact h1 ▸ List.mem_cons_self

theorem bi_op {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : Raw P s) (h : BI P s cm) {s0 : St V} (o : Op P.A s.st s0) :
    BI P { s with st := s0 } cm := by
  have I' := ainv_op i.inv h.ainv o
  refine ⟨I', fun x hx => ?_, sh_op i o h.sh⟩
  rcases hx with hx | hx | hx
  · rcases log_op o hx with h1 | ⟨a, c, ha, _, _, _, r, hr, rfl⟩
    · exact dd_op i o (h.dd x (.inl h1))
    · have hl := I'.dead _ hx
      have ho := old_run i ha (List.mem_filter.1 hr).1
      refine ⟨hl, fun f hf y hy he => old_ne i ho hf (by rw [← he, ((i.fk f hf).own y hy).1]), fun f hf he => absurd he (old_ne i ho hf)⟩
  · exact dd_op i o (h.dd x (.inr (.inl hx)))
  · exact dd_op i o (h.dd x (.inr (.inr hx)))

theorem ainv_clock {st : St V} (I : AInv st) {t : Nat} (ht : st.clock ≤ t) : AInv { st with clock := t + 1 } := by
  have hf : ∀ x, NotLive st x ∧ Fresh st x → NotLive { st with clock := t + 1 } x ∧ Fresh { st with clock := t + 1 } x :=
    fun x h => ⟨h.1, h.2.1, fun h0 => ⟨by have := (h.2.2 h0).1; simp only; omega, (h.2.2 h0).2⟩⟩
  exact ⟨fun b hb r hr => ⟨(I.bat b hb r hr).1, by have := (I.bat b hb r hr).2.1; simp only; omega, (I.bat b hb r hr).2.2⟩, I.part, I.hel,
    fun x hx => hf x (I.dead x hx), fun j c hc => hf _ (I.shown j c hc)⟩

/-- A fork that becomes an open batch keeps the invariant of the identities. -/
theorem ainv_insert {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : Raw P s) (h : BI P s cm) {f : Batch V} (hf : f ∈ s.forks) :
    AInv { s.st with bs := insertB f s.st.bs, hist := s.st.hist ++ f.ws } := by
  have k := i.fk f hf
  have I := h.ainv
  have hdd : ∀ x, Dd s x → NotLive { s.st with bs := insertB f s.st.bs, hist := s.st.hist ++ f.ws } x ∧
      Fresh { s.st with bs := insertB f s.st.bs, hist := s.st.hist ++ f.ws } x := by
    intro x hx
    refine ⟨⟨fun b hb r hr => ?_, hx.live.1.2⟩, hx.live.2.1, fun h0 => ⟨(hx.live.2.2 h0).1, fun b hb he => ?_⟩⟩
    · rcases mem_insertB hb with hb | rfl
      · exact hx.live.1.1 b hb r hr
      · exact hx.fk b hf r hr
    · rcases mem_insertB hb with hb | rfl
      · exact (hx.live.2.2 h0).2 b hb he
      · exact hx.fkseq b hf he
  have hbid : ∀ b ∈ s.st.bs, ∀ r ∈ b.runs, r.rid.bid ≠ f.id :=
    fun b hb r hr he => k.open' b hb (he ▸ i.inv.ci.own b hb r hr)
  refine ⟨fun b hb r hr => ?_, fun b hb a ha r hr r' hr' he => ?_, I.hel, fun x hx => hdd x (h.dd x (.inl hx)),
    fun j c hc => hdd _ (dd_shown i I hc)⟩
  · rcases mem_insertB hb with hb | hb
    · obtain ⟨h1, h2, h3, h4⟩ := I.bat b hb r hr
      refine ⟨h1, h2, h3, fun hne a ha => ?_⟩
      rcases mem_insertB ha with ha | ha
      · exact h4 hne a ha
      · rw [ha]; exact Ne.symm (hbid b hb r hr)
    · rw [hb] at hr ⊢
      obtain ⟨h1, h2⟩ := k.own r hr
      exact ⟨by rw [h1]; exact k.pos, by rw [h1]; exact k.lt, fun _ => h2, fun hne => absurd h1 hne⟩
  · rcases mem_insertB hb with hb | hb <;> rcases mem_insertB ha with ha | ha
    · exact I.part b hb a ha r hr r' hr' he
    · rw [ha] at hr'
      exact absurd (he.trans (k.own r' hr').1) (hbid b hb r hr)
    · rw [hb] at hr
      exact absurd (he.symm.trans (k.own r hr).1) (hbid a ha r' hr')
    · rw [hb, ha]

theorem log_pre {st : St V} (e : Event V) {x : Rid} : Ev.abort x ∈ (pre st e).log ↔ Ev.abort x ∈ st.log := by
  cases e with
  | update t ws => simp only [pre]; split <;> exact Iff.rfl
  | resolve r v => simp only [pre]; split <;> simp

theorem pre_shown_rev (st : St V) (e : Event V) : (pre st e).shown = st.shown ∧ (pre st e).rev = st.rev := by
  cases e with
  | update t ws => simp only [pre]; split <;> exact ⟨rfl, rfl⟩
  | resolve r v => simp only [pre]; split <;> exact ⟨rfl, rfl⟩

theorem bi_fpre {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : FInv P s) (h : BI P s cm) (e : FEvent V) :
    BI P (fpre P s e) cm := by
  have r := raw_of i
  have hck := i.inv.base.clock
  cases e with
  | input e =>
    cases e with
    | update t ws =>
      have hd : ∀ x, Dd s x → Dd (fpre P s (.input (.update t ws))) x := by
        intro x hx
        simp only [fpre, pre]
        split
        · rename_i ht
          have hm : ∀ b ∈ (addBatch s.st t ws).bs, b ∈ s.st.bs ∨ b = newBatch t ws := by
            intro b hb; simpa [addBatch] using hb
          refine dd_mono (s' := { s with st := addBatch s.st t ws }) hck (fun b' hb' y hy => ?_) (fun y hy => ⟨y, hy, rfl⟩) rfl (by simp only [addBatch]; omega) (fun b' hb' => ?_)
            (fun f hf y hy => ⟨f, hf, y, hy, rfl⟩) (fun f hf => .inl ⟨f, hf, rfl, rfl⟩) hx
          · rcases hm b' hb' with hb' | rfl
            · exact ⟨b', .inl hb', y, hy, rfl⟩
            · simp [newBatch] at hy
          · rcases hm b' hb' with hb' | rfl
            · exact .inl ⟨b', .inl hb', rfl, rfl⟩
            · exact .inr ht
        · exact hx
      refine ⟨ainv_pre h.ainv (.update t ws), fun x hx => hd x (h.dd x ?_), fun j c hc => ?_⟩
      · rcases hx with hx | hx
        · exact .inl ((log_pre _).1 hx)
        · exact .inr hx
      · have e1 := pre_shown_rev s.st (.update t ws)
        change (pre s.st (.update t ws)).shown j = some c at hc
        change P.A.pb j ∈ (pre s.st (.update t ws)).rev
        rw [e1.1] at hc; rw [e1.2]; exact h.sh j c hc
    | resolve y v =>
      have hd : ∀ x, Dd s x → Dd (fpre P s (.input (.resolve y v))) x := by
        intro x hx
        have hff : ∀ f' ∈ s.forks.map (fun f => { f with runs := f.runs.map (resolveRun y v) }), ∀ r ∈ f'.runs,
            ∃ f ∈ s.forks, ∃ r0 ∈ f.runs, r0.rid = r.rid := by
          intro f' hf' r hr
          obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
          exact ⟨f, hf, r0, hr0, (resolveRun_rid _ _ _).symm⟩
        have hfn : ∀ f' ∈ s.forks.map (fun f => { f with runs := f.runs.map (resolveRun y v) }),
            (∃ f ∈ s.forks, f.id = f'.id ∧ f.nseq = f'.nseq) ∨ s.st.clock ≤ f'.id := by
          intro f' hf'
          obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
          exact .inl ⟨f, hf, rfl, rfl⟩
        simp only [fpre, pre]
        split
        · refine dd_mono (s' := { s with
              st := { s.st with
                bs := s.st.bs.map (fun b => { b with runs := b.runs.map (resolveRun y v) }),
                held := s.st.held.map (resolveRun y v), log := s.st.log ++ [.settle y] },
              forks := s.forks.map (fun f => { f with runs := f.runs.map (resolveRun y v) }) }) hck (fun b' hb' r hr => ?_) (fun r hr => ?_) rfl (Nat.le_refl _) (fun b' hb' => ?_) hff hfn hx
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
            obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
            exact ⟨b, .inl hb, r0, hr0, (resolveRun_rid _ _ _).symm⟩
          · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
            exact ⟨r0, hr0, (resolveRun_rid _ _ _).symm⟩
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
            exact .inl ⟨b, .inl hb, rfl, rfl⟩
        · exact dd_mono (s' := { s with forks := s.forks.map (fun f => { f with runs := f.runs.map (resolveRun y v) }) }) hck
            (fun b' hb' r hr => ⟨b', .inl hb', r, hr, rfl⟩) (fun r hr => ⟨r, hr, rfl⟩) rfl (Nat.le_refl _)
            (fun b' hb' => .inl ⟨b', .inl hb', rfl, rfl⟩) hff hfn hx
      refine ⟨ainv_pre h.ainv (.resolve y v), fun x hx => hd x (h.dd x ?_), fun j c hc => ?_⟩
      · rcases hx with hx | hx
        · exact .inl ((log_pre _).1 hx)
        · exact .inr hx
      · have e1 := pre_shown_rev s.st (.resolve y v)
        change (pre s.st (.resolve y v)).shown j = some c at hc
        change P.A.pb j ∈ (pre s.st (.resolve y v)).rev
        rw [e1.1] at hc; rw [e1.2]; exact h.sh j c hc
  | fork t ws =>
    simp only [fpre]
    split
    · rename_i ht
      refine ⟨ainv_clock h.ainv ht, fun x hx => ?_, h.sh⟩
      have hx0 := h.dd x hx
      refine dd_mono (s' := { s with st := { s.st with clock := t + 1 }, forks := s.forks ++ [newBatch t ws] }) hck
        (fun b' hb' y hy => ⟨b', .inl hb', y, hy, rfl⟩) (fun y hy => ⟨y, hy, rfl⟩) rfl (by simp only; omega)
        (fun b' hb' => .inl ⟨b', .inl hb', rfl, rfl⟩) (fun f hf y hy => ?_) (fun f hf => ?_) hx0
      · simp only [List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · exact ⟨f, hf, y, hy, rfl⟩
        · simp [newBatch] at hy
      · simp only [List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · exact .inl ⟨f, hf, rfl, rfl⟩
        · exact .inr ht
    · exact h
  | commitFork t =>
    simp only [fpre]
    cases hff : Pkg08Async03.findFork s t with
    | none => exact h
    | some f =>
      obtain ⟨hfm, hfid⟩ := findFork_spec hff
      have hd : ∀ x, Dd s x → Dd ({ s with
          st := { s.st with bs := insertB f s.st.bs, hist := s.st.hist ++ f.ws }, forks := s.forks.filter (fun g => decide (g.id ≠ t)),
          flog := s.flog ++ f.runs.filterMap (fun r => if P.A.sig r.rid.expr then (s.st.shown r.rid.expr).map (·.rid) else none) }) x := by
        intro x hx
        refine dd_mono (s' := { s with
          st := { s.st with bs := insertB f s.st.bs, hist := s.st.hist ++ f.ws }, forks := s.forks.filter (fun g => decide (g.id ≠ t)),
          flog := s.flog ++ f.runs.filterMap (fun r => if P.A.sig r.rid.expr then (s.st.shown r.rid.expr).map (·.rid) else none) }) hck
          (fun b' hb' y hy => ?_) (fun y hy => ⟨y, hy, rfl⟩) rfl (Nat.le_refl _) (fun b' hb' => ?_)
          (fun g hg y hy => ⟨g, (List.mem_filter.1 hg).1, y, hy, rfl⟩) (fun g hg => .inl ⟨g, (List.mem_filter.1 hg).1, rfl, rfl⟩) hx
        · rcases mem_insertB hb' with hb' | rfl
          · exact ⟨b', .inl hb', y, hy, rfl⟩
          · exact ⟨b', .inr hfm, y, hy, rfl⟩
        · rcases mem_insertB hb' with hb' | rfl
          · exact .inl ⟨b', .inl hb', rfl, rfl⟩
          · exact .inl ⟨b', .inr hfm, rfl, rfl⟩
      refine ⟨ainv_insert r h hfm, fun x hx => hd x ?_, h.sh⟩
      rcases hx with hx | hx | hx
      · exact h.dd x (.inl hx)
      · rcases List.mem_append.1 hx with hx | hx
        · exact h.dd x (.inr (.inl hx))
        · obtain ⟨y, _, hy⟩ := List.mem_filterMap.1 hx
          split at hy
          · cases hs : s.st.shown y.rid.expr with
            | none => rw [hs] at hy; cases hy
            | some c => rw [hs] at hy; cases hy; exact dd_shown r h.ainv hs
          · cases hy
      · exact h.dd x (.inr (.inr hx))
  | discard t =>
    simp only [fpre]
    cases hff : Pkg08Async03.findFork s t with
    | none => exact h
    | some f =>
      obtain ⟨hfm, hfid⟩ := findFork_spec hff
      have k := r.fk f hfm
      refine ⟨h.ainv, fun x hx => ?_, h.sh⟩
      have hd : ∀ x, Dd s x → Dd ({ s with
          forks := s.forks.filter (fun g => decide (g.id ≠ t)),
          flog := s.flog ++ (f.runs.filter (fun r => P.A.sig r.rid.expr && !r.blk)).map (·.rid) }) x := fun x hx =>
        ⟨hx.live, fun g hg => hx.fk g (List.mem_filter.1 hg).1, fun g hg => hx.fkseq g (List.mem_filter.1 hg).1⟩
      rcases hx with hx | hx | hx
      · exact hd x (h.dd x (.inl hx))
      · rcases List.mem_append.1 hx with hx | hx
        · exact hd x (h.dd x (.inr (.inl hx)))
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          have hyr := (List.mem_filter.1 hy).1
          obtain ⟨hb, _⟩ := k.own y hyr
          have hgne : ∀ g ∈ s.forks.filter (fun g => decide (g.id ≠ t)), g ∈ s.forks ∧ g.id ≠ y.rid.bid := by
            intro g hg
            obtain ⟨h1, h2⟩ := List.mem_filter.1 hg
            exact ⟨h1, by rw [hb, hfid]; simpa using h2⟩
          refine ⟨⟨⟨fun b hbm z hz he => ?_, fun z hz he => ?_⟩, fun h0 => ?_, fun _ => ⟨by rw [hb]; exact k.lt, fun b hbm he => ?_⟩⟩,
            fun g hg z hz he => ?_, fun g hg he => absurd he (hgne g hg).2⟩
          · have := i.inv.ci.own b hbm z hz
            rw [he, hb] at this; exact k.open' b hbm this
          · have := i.inv.ci.held z hz
            have h2 := k.pos
            rw [he, hb] at this; omega
          · have h2 := k.pos; omega
          · have := i.inv.si.own b hbm
            rw [he, hb] at this; exact absurd this (k.open' b hbm)
          · exact (hgne g hg).2 (by rw [← he, ((r.fk g (hgne g hg).1).own z hz).1])
      · exact hd x (h.dd x (.inr (.inr hx)))

/-! ### Every state between two operations -/

/-- `follow` reads only the forks and the effects of the state before. -/
theorem follow_with (P : Comp V) (s : Pkg08Async03.FSt V) (s0 st' : St V) : follow P s st' = follow P { s with st := s0 } st' := rfl

theorem raw_op {P : Comp V} (hP : P.WF) {s : Pkg08Async03.FSt V} (i : FInv P s) {s0 : St V} (o : Op P.A s.st s0) : Raw P { s with st := s0 } :=
  ⟨op_inv hP.app i.inv i.valid i.validH o, fun f hf => fk_sub (i.forks f hf).1 (sub_op o) (op_rev o), i.fnd⟩

theorem bi_opf {P : Comp V} (hP : P.WF) {s : Pkg08Async03.FSt V} {cm : List Rid} (i : FInv P s) (h : BI P s cm) {s0 : St V} (o : Op P.A s.st s0) :
    BI P (mark P (follow P s (revalAll P.A s0)) cm).s (mark P (follow P s (revalAll P.A s0)) cm).cm :=
  bi_mark (raw_of (op_follow hP i o)) (bi_follow (s := { s with st := s0 }) hP (raw_op hP i o) (bi_op (raw_of i) h o))

theorem bi_start {P : Comp V} (hP : P.WF) {s : Pkg08Async03.FSt V} {cm : List Rid} (i : FInv P s) (h : BI P s cm) (e : FEvent V) :
    BI P (mark P (fstart P s e) cm).s (mark P (fstart P s e) cm).cm :=
  bi_mark (raw_of (fstart_inv hP i e)) (bi_follow hP (fpre_raw i e) (bi_fpre i h e))

/-- The first operation after an input is `CommitBatch` of a committed fork, or nothing. -/
theorem ffirst_cases {P : Comp V} (s : Pkg08Async03.FSt V) (e : FEvent V) :
    (∃ s0, Op P.A (fstart P s e).st s0 ∧ ffirst P s e = follow P (fstart P s e) (revalAll P.A s0)) ∨ ffirst P s e = fstart P s e := by
  unfold ffirst
  split
  · rename_i c hc
    obtain ⟨h1, h2, _⟩ := forkReady_spec hc
    obtain ⟨s0, o, he⟩ := commitOrMerge_op (A := P.A) h1 h2
    exact .inl ⟨s0, o, by rw [he]⟩
  · exact .inr rfl

theorem fadvance_cases {P : Comp V} {s s' : Pkg08Async03.FSt V} (h : fadvance P s = some s') :
    ∃ s0, Op P.A s.st s0 ∧ s' = follow P s (revalAll P.A s0) := by
  obtain ⟨h1, h2⟩ := fadvance_st h
  obtain ⟨s0, o, he⟩ := advance_op h1
  exact ⟨s0, o, by rw [h2, he]⟩

theorem mark_mark {P : Comp V} (s : Pkg08Async03.FSt V) (cm : List Rid) : mark P s (mark P s cm).cm = mark P s cm := by
  have : ((cmNow P.A s.st).filter (fun x => !decide (x ∈ (mark P s cm).cm))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [mem_mark.2 (.inr hx)]
  unfold mark at this ⊢
  simp only at this ⊢
  rw [this, List.append_nil]

theorem bi_loop {P : Comp V} (hP : P.WF) {t : TSt V} (h : TLoop P t) : BI P t.s t.cm := by
  have hstab : ∀ (n : Nat) {t : TSt V}, FInv P t.s → BI P t.s t.cm → BI P (tstab P n t).s (tstab P n t).cm := by
    intro n
    induction n with
    | zero => intro t _ h; exact h
    | succ n ih =>
      intro t i h
      simp only [tstab]
      split
      · exact h
      · rename_i s' he
        obtain ⟨s0, o, hs⟩ := fadvance_cases he
        subst hs
        exact ih (t := mark P _ _) (op_follow hP i o) (bi_opf hP i h o)
  have hinit : BI P (mark P (finit0 P) []).s (mark P (finit0 P) []).cm := by
    have hr : Raw P (Pkg08Async03.FSt.empty : Pkg08Async03.FSt V) :=
      ⟨⟨empty_base P.A, Conn.empty_si, List.Pairwise.nil, ci_empty⟩, by simp [Pkg08Async03.FSt.empty], by simp [Pkg08Async03.FSt.empty]⟩
    refine bi_mark (raw_of (finit0_inv hP)) (bi_follow hP hr ⟨ainv_empty, fun x hx => ?_, by simp [Pkg08Async03.FSt.empty, St.empty]⟩)
    rcases hx with hx | hx | hx <;> simp [Pkg08Async03.FSt.empty, St.empty] at hx
  have hfirst : ∀ {t : TSt V} (e : FEvent V), FInv P t.s → BI P t.s t.cm →
      BI P (mark P (ffirst P t.s e) (mark P (fstart P t.s e) t.cm).cm).s (mark P (ffirst P t.s e) (mark P (fstart P t.s e) t.cm).cm).cm := by
    intro t e i h
    have i1 := fstart_inv hP i e
    have h1 := bi_start hP i h e
    rcases ffirst_cases (P := P) t.s e with ⟨s0, o, he⟩ | he
    · rw [he]; exact bi_opf hP i1 h1 o
    · rw [he, mark_mark]; exact h1
  have hreach : ∀ {t : TSt V}, TReach P t → BI P t.s t.cm := by
    intro t h
    induction h with
    | init => exact hstab _ (t := mark P _ _) (finit0_inv hP) hinit
    | step e hr ih => exact hstab _ (t := mark P _ _) (ffirst_inv hP (freach_inv hP (treach_freach hr)) e) (hfirst e (freach_inv hP (treach_freach hr)) ih)
  induction h with
  | init => exact hinit
  | start e hr => exact bi_start hP (freach_inv hP (treach_freach hr)) (hreach hr) e
  | first e hr => exact hfirst e (freach_inv hP (treach_freach hr)) (hreach hr)
  | next hl he ih =>
    obtain ⟨s0, o, hs⟩ := fadvance_cases he
    subst hs
    exact bi_opf hP (floop_inv hP (tloop_floop hl)) ih o

/-- **An evaluation whose signal is aborted is over** (async.abort.rerun): in every state, no open batch, no
  fork and no content that does not show yet has it as its run. -/
theorem aborted_over {P : Comp V} (hP : P.WF) {t : TSt V} (h : TLoop P t) {x : Rid} (hx : Ab t x) : Dd t.s x :=
  (bi_loop hP h).dd x hx

end SvelteAsync.Full.Pkg08Async05
