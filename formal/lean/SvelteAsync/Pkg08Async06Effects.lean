/-
  Annex D.9 (SvelteAsync), work package 08-async-06: when effects run, and when their signals are aborted.

  * async.batch.effects: `effects_wait`, `no_commit_no_run`, `effects_current`, `changed_runs`;
  * async.pending.effects-deferred: `deferred_waits`, `deferred_not_run`, `effects_current`;
  * async.effect-pending.reactive: `pending_reader_runs`, `pending_reader_current`;
  * async.abort.effect: `signal_usable`, `effect_signal_iff`, `abort_before_run`, `speculative_keeps_signal`,
    and, for synchronous deriveds that async expressions read and that read no async derived, `derived_signal`.
-/
import SvelteAsync.Pkg08Async06Base

namespace SvelteAsync.Full.Pkg08Async06

open SvelteAsync (W Rid srcVal)
open SvelteAsync.Full.Conn (Cmtd)
open SvelteAsync.Full.Pkg08Async03
  (Comp FEvent fstart ffirst fadvance finit0 fpre Live FLoop StillOr Still commitsOf Quiet Keep erase)
open SvelteAsync.Full.Pkg08Async05 (TSt mark tstep tinit TReach TLoop TOp TLater Ab Evl SigSync Current InViewOf)

set_option linter.unusedSectionVars false

variable {V : Type}

theorem reads_and {P P' : RKey → Prop} : ∀ {p : RP V}, p.Reads P → p.Reads P' → p.Reads (fun k => P k ∧ P' k)
  | .pure _, _, _ => trivial
  | .read _ _, h, h' => ⟨⟨h.1, h'.1⟩, fun x => reads_and (h.2 x) (h'.2 x)⟩
  | .signal c, h, h' => reads_and (p := c) h h'

section
variable [DecidableEq V] [Inhabited V]

/-! ## Two states that agree on what a reaction can read -/

/-- If two states agree on the signals, async signals and counts of a set of keys that contains, with a derived,
  what the derived reads, then they agree on the whole set (sec-get). -/
theorem wo_agree {Q : Prog V} (hQ : Q.WF) {s s' : Pkg08Async03.FSt V} {pc pc' : Nat → Nat} {S : RKey → Prop}
    (hc : ∀ d, S (.drv d) → (Q.drv d).Reads S) (hk : ∀ k, S (.key k) → ko Q s' k = ko Q s k)
    (hp : ∀ B, S (.pend B) → Q.num (pc' B) = Q.num (pc B)) : ∀ k, S k → wo Q s' pc' k = wo Q s pc k := by
  have hd : ∀ d, S (.drv d) → dval Q s' pc' d = dval Q s pc d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro h
      rw [dval_eq hQ, dval_eq hQ]
      congr 1
      refine run_congr (P := fun k => S k ∧ Vis Q (Q.du d) (fun e => e < d) k) (fun k hs => ?_) (reads_and (hc d h) (hQ.drv d))
      match k with
      | .key k => exact hk k hs.1
      | .pend B => exact congrArg some (hp B hs.1)
      | .drv e => exact ih e hs.2.1 hs.1
  intro k h
  match k with
  | .key k => exact hk k h
  | .pend B => exact congrArg some (hp B h)
  | .drv d => exact hd d h

/-- Reaction `i` does not read `$effect.pending()`, neither itself nor through a derived. -/
def CountFree (Q : Prog V) (i : Nat) : Prop :=
  ∃ D : Nat → Prop, (∀ d, D d → (Q.drv d).Reads (fun k => match k with | .pend _ => False | .drv e => D e | _ => True)) ∧
    (Q.rx i).body.Reads (fun k => match k with | .pend _ => False | .drv e => D e | _ => True)

/-! ## The events of one reaction -/

/-- The reaction of an event. -/
def XEv.of : XEv V → Nat
  | .run r => r.i
  | .abort i _ => i

/-- The events of reaction `i`. -/
def evs (x : XSt V) (i : Nat) : List (XEv V) := x.log.filter (fun e => decide (e.of = i))

theorem mem_evs {x : XSt V} {i : Nat} {e : XEv V} : e ∈ evs x i ↔ e ∈ x.log ∧ e.of = i := by simp [evs]

theorem evs_abortOf {o : Option (Rec V)} {i j : Nat} (h : ∀ c, o = some c → c.i = j) (hij : j ≠ i) :
    (abortOf o).filter (fun e => decide (e.of = i)) = [] := by
  unfold abortOf
  split
  · rename_i c
    split
    · simp [XEv.of, h c rfl, hij]
    · rfl
  · rfl

theorem visit_evs_ne {Q : Prog V} {x : XSt V} (h : LInv Q x) {i j : Nat} (hij : j ≠ i) : evs (visit Q x j) i = evs x i := by
  have hf : evs (fire Q x j) i = evs x i := by
    unfold fire
    split
    · rfl
    · simp only [evs, List.filter_append, evs_abortOf (fun c hc => (h.cur j c hc).1) hij, List.append_nil]
      simp [XEv.of, hij]
  unfold visit
  repeat' split
  all_goals first
    | rfl
    | exact hf

/-- A visit of all reactions does nothing to a reaction whose last run read the current values. -/
theorem fold_quiet {Q : Prog V} {i : Nat} {c : Rec V} : ∀ (l : List Nat) {x : XSt V}, LInv Q x → TLoop Q.P x.t →
    (x.dead i = false → x.cur i = some c ∧ consR (wo Q x.t.s x.pc) c.deps = true) →
    (l.foldl (visit Q) x).cur i = x.cur i ∧ evs (l.foldl (visit Q) x) i = evs x i
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | j :: l, x, h, ht, hc => by
    obtain ⟨t1, t2, t3⟩ := visit_t Q x j
    have key : (visit Q x j).cur i = x.cur i ∧ evs (visit Q x j) i = evs x i := by
      by_cases hij : j = i
      · subst hij
        have : visit Q x j = x := by
          unfold visit
          split
          · rename_i hm
            obtain ⟨h1, h2⟩ := hc (mayRun_spec hm).1
            simp only [h1, h2, ite_true]
          · rfl
        rw [this]; exact ⟨rfl, rfl⟩
      · exact ⟨visit_cur (fun h => hij h.symm), visit_evs_ne h hij⟩
    have := fold_quiet l (visit_inv h ht j) (by rw [t1]; exact ht)
      (by rw [t1, t2, t3, key.1]; exact hc)
    exact ⟨this.1.trans key.1, this.2.trans key.2⟩

theorem destroy_evs {x : XSt V} {is : List Nat} {i : Nat} (hc : ∀ j c, x.cur j = some c → c.i = j)
    (h : (destroy x is).dead i = false) : evs (destroy x is) i = evs x i := by
  simp only [destroy, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  simp only [evs, destroy, List.filter_append]
  suffices hs : ∀ l : List Nat, i ∉ l → ((l.map (fun j => abortOf (x.cur j))).flatten).filter (fun e => decide (e.of = i)) = [] by
    rw [hs _ (fun hm => h.2 (List.mem_eraseDups.1 (List.mem_filter.1 hm).1)), List.append_nil]
  intro l
  induction l with
  | nil => intro _; rfl
  | cons j l ih =>
    intro hl
    simp only [List.mem_cons, not_or] at hl
    simp only [List.map_cons, List.flatten_cons, List.filter_append, ih hl.2, List.append_nil]
    exact evs_abortOf (hc j) (fun h => hl.1 h.symm)

/-! ## Logs grow -/

theorem visit_log (Q : Prog V) (x : XSt V) (i : Nat) : ∀ e ∈ x.log, e ∈ (visit Q x i).log := by
  unfold visit
  repeat' split
  all_goals first
    | exact fun _ h => h
    | (unfold fire; split
       · exact fun _ h => h
       · exact fun e h => by simp [h])

theorem fold_log (Q : Prog V) : ∀ (l : List Nat) (x : XSt V), ∀ e ∈ x.log, e ∈ (l.foldl (visit Q) x).log
  | [], _, _, h => h
  | i :: l, x, e, h => fold_log Q l _ e (visit_log Q x i e h)

theorem xop_log {Q : Prog V} {x x' : XSt V} (o : XOp Q x x') : ∀ e ∈ x.log, e ∈ x'.log := by
  cases o with
  | @op t' _ => exact fold_log Q (order Q) { x with t := t' }
  | tick => exact fold_log Q (order Q) { x with pc := countNow Q x.t.s }
  | destroy is => exact fun e h => List.mem_append_left _ h

theorem xlater_log {Q : Prog V} {x x' : XSt V} (l : XLater Q x x') : ∀ e ∈ x.log, e ∈ x'.log := by
  induction l with
  | refl => exact fun _ h => h
  | step _ o ih => exact fun e h => xop_log o e (ih e h)

/-! ## async.batch.effects -/

theorem commits_mono {P : Comp V} (hP : P.WF) {t t' : TSt V} (l : TLater P t t') :
    ∃ ext, commitsOf t'.s.st.log = commitsOf t.s.st.log ++ ext := by
  obtain ⟨_, ext, he, _⟩ := tlater_keep hP l
  exact ⟨commitsOf ext, by rw [he, Pkg08Async03.commitsOf_append]⟩

/-- Without a commit, what a reaction of shown content reads has not changed. -/
theorem still_cons {Q : Prog V} (hQ : Q.WF) {s s' : Pkg08Async03.FSt V} (hB : Base Q.P.A s.st) (q : Quiet Q.P.A s.st s'.st)
    {pc pc' : Nat → Nat} {i : Nat} (hU : (Q.rx i).unit ∈ s.st.rev) (hf : CountFree Q i) {d : List (RKey × V)}
    (hd : ∀ p ∈ d, Vis Q (Q.rx i).unit (fun _ => True) p.1) (hd' : ∀ D : Nat → Prop,
      (Q.rx i).body.Reads (fun k => match k with | .pend _ => False | .drv e => D e | _ => True) →
      ∀ p ∈ d, (match p.1 with | .pend _ => False | .drv e => D e | _ => True : Prop))
    (h : consR (wo Q s pc) d = true) : consR (wo Q s' pc') d = true := by
  obtain ⟨D, h1, h2⟩ := hf
  let S : RKey → Prop := fun k => (match k with | .pend _ => False | .drv e => D e | _ => True : Prop) ∧
    ∃ U ∈ s.st.rev, Vis Q U (fun _ => True) k
  have agree := wo_agree hQ (s := s) (s' := s') (pc := pc) (pc' := pc') (S := S) (fun e he => ?_) (fun k hk => ?_) (fun B hB => hB.1.elim)
  · rw [consR_iff] at h ⊢
    intro p hp
    rw [agree p.1 ⟨hd' D h2 p hp, _, hU, hd p hp⟩]; exact h p hp
  · obtain ⟨g1, U, g2, g3⟩ := he
    exact reads_mono (fun k hk => ⟨hk.1, Q.du e, anc_rev hB g3.2 g2, by
      match k with
      | .key (.sig _) => trivial
      | .key (.asy k) => exact hk.2
      | .pend _ => trivial
      | .drv d => exact ⟨trivial, hk.2.2⟩⟩) (reads_and (h1 e g1) (hQ.drv e))
  · obtain ⟨_, U, g2, g3⟩ := hk
    cases k with
    | sig x => simp only [ko, hO, sigma, q.done]
    | asy k =>
      have hr := anc_rev hB g3.2 g2
      simp only [ko, hO, ite_eq_left hr, ite_eq_left (q.rev _ hr), q.shown k hr]

/-- **Effects do not run until a batch is committed** (async.batch.effects). Take any state and any inputs
  after it (updates, settlements, forks, microtasks, destructions) in which no batch is committed. A
  reaction of content that shows, `$effect.pre`, `$effect` or an expression of the template, that does not read
  `$effect.pending()`, does not run, whatever the open batches have written; if it has not been destroyed,
  its signal is not aborted either. -/
theorem no_commit_no_run {Q : Prog V} (hQ : Q.WF) {x x' : XSt V} (h : XLoop Q x) (l : XLater Q x x')
    (hc : commitsOf x'.t.s.st.log = commitsOf x.t.s.st.log) {i : Nat} (hi : i < Q.nR) (hU : (Q.rx i).unit ∈ x.t.s.st.rev)
    (hf : CountFree Q i) :
    (∀ r, .run r ∈ x'.log → r.i = i → .run r ∈ x.log) ∧ (x'.dead i = false → evs x' i = evs x i) := by
  suffices hs : ∀ {x'}, XLater Q x x' → commitsOf x'.t.s.st.log = commitsOf x.t.s.st.log →
      (∀ r, .run r ∈ x'.log → r.i = i → .run r ∈ x.log) ∧ (x'.dead i = false → evs x' i = evs x i) from hs l hc
  intro x' l
  induction l with
  | refl => exact fun _ => ⟨fun r h _ => h, fun _ => rfl⟩
  | @step y z l o ih =>
    intro hc
    have hy := xlater_loop h l
    have hz := XLoop.step hy o
    have ly := xlater_t l
    -- no commit before either
    have hcy : commitsOf y.t.s.st.log = commitsOf x.t.s.st.log := by
      obtain ⟨e1, g1⟩ := commits_mono hQ.comp ly
      obtain ⟨e2, g2⟩ := commits_mono hQ.comp (xlater_t (XLater.step .refl o))
      rw [hc, g1, List.append_assoc] at g2
      have := List.self_eq_append_right.1 g2
      rw [g1, (List.append_eq_nil_iff.1 this).1, List.append_nil]
    obtain ⟨ih1, ih2⟩ := ih hcy
    have hB : Base Q.P.A y.t.s.st := (Pkg08Async03.floop_inv hQ.comp (Pkg08Async05.tloop_floop (xloop_t hy))).inv.base
    have hUy : (Q.rx i).unit ∈ y.t.s.st.rev := tlater_rev ly _ hU
    have li := xloop_inv hy
    -- the last run is current in `y`
    have hcur : y.dead i = false → ∃ c, y.cur i = some c ∧ consR (wo Q y.t.s y.pc) c.deps = true := by
      intro hd
      have hm : mayRun Q y i = true := by simp [mayRun, hd, hUy]
      have := xloop_fresh hy i hi hm
      have hb := body_total hQ hB y.pc hUy
      unfold Idle at this
      split at this
      · rename_i c hc
        rcases this with h1 | h1
        · exact ⟨c, hc, h1⟩
        · rw [h1] at hb; cases hb
      · rw [created_shown hQ hB hUy] at this
        rcases this with h1 | h1
        · cases h1
        · rw [h1] at hb; cases hb
    -- a visit of all reactions in `z`'s state does nothing to `i`
    have visit_all : ∀ (t' : TSt V) (pc' : Nat → Nat), TLater Q.P y.t t' → Quiet Q.P.A y.t.s.st t'.s.st → ∀ l : List Nat,
        evs (l.foldl (visit Q) { y with t := t', pc := pc' }) i = evs y i := by
      intro t' pc' lt q l
      have hl := linv_move li pc' lt
      have ht' := Pkg08Async05.tlater_loop (xloop_t hy) lt
      cases hd : y.dead i with
      | true => exact (fold_quiet (c := ⟨0, 0, [], false, default, y.t.s, y.pc⟩) l hl ht'
          (fun h1 => by rw [show y.dead i = false from h1] at hd; cases hd)).2
      | false =>
        obtain ⟨c, h1, h2⟩ := hcur hd
        refine (fold_quiet (c := c) l hl ht' (fun _ => ⟨h1, ?_⟩)).2
        obtain ⟨g1, g2⟩ := li.cur i c h1
        have hrun := (li.rcd c g2).1
        rw [g1] at hrun
        exact still_cons hQ hB q hUy hf (run_reads (hQ.body i) hrun) (fun D hD => run_reads hD hrun) h2
    have fin : evs z i = evs y i ∧ z.dead i = y.dead i →
        (∀ r, .run r ∈ z.log → r.i = i → .run r ∈ x.log) ∧ (z.dead i = false → evs z i = evs x i) := by
      rintro ⟨g1, g2⟩
      refine ⟨fun r hr hri => ih1 r ?_ hri, fun hd => g1.trans (ih2 (g2 ▸ hd))⟩
      have : XEv.run r ∈ evs z i := mem_evs.2 ⟨hr, hri⟩
      rw [g1] at this; exact (mem_evs.1 this).1
    cases o with
    | @op t' o =>
      refine fin ⟨visit_all t' y.pc (.step .refl o) ?_ _, congrFun (foldl_t Q _ _).2.2 i⟩
      rcases top_still hQ.comp o with h1 | h1
      · exact h1.quiet
      · rw [put_t] at hc; rw [hc, ← hcy] at h1; exact absurd h1 (Nat.lt_irrefl _)
    | tick => exact fin ⟨visit_all y.t _ .refl ⟨rfl, rfl, fun _ _ => rfl, fun _ h => h⟩ _, congrFun (foldl_t Q _ _).2.2 i⟩
    | destroy is =>
      refine ⟨fun r hr hri => ih1 r ?_ hri, fun hd => ?_⟩
      · simp only [destroy, List.mem_append, List.mem_flatten, List.mem_map] at hr
        rcases hr with h1 | ⟨_, ⟨_, _, rfl⟩, h1⟩
        · exact h1
        · exact absurd h1 run_not_abortOf
      · have hdy : y.dead i = false := by
          simp only [destroy, Bool.or_eq_false_iff] at hd; exact hd.1
        rw [destroy_evs (fun j c h => (li.cur j c h).1) hd]; exact ih2 hdy

theorem erase_eq {P : Comp V} {s : Pkg08Async03.FSt V} (i : Pkg08Async03.FInv P s) {ids : List Nat}
    (h : ∀ n ∈ ids, 0 < n ∧ ¬ Cmtd s.st n) : erase ids s.st = s.st := by
  have hsh : ∀ j c, s.st.shown j = some c → c.rid.bid ∉ ids := by
    intro j c hc hm
    rcases i.inv.ci.shownC j c hc with h0 | h0
    · have := (h _ hm).1; omega
    · exact (h _ hm).2 h0
  unfold erase
  have e1 : s.st.done.filter (fun w => decide (w.bid ∉ ids)) = s.st.done :=
    List.filter_eq_self.2 (fun w hw => by simpa using fun hm => (h _ hm).2 (i.inv.ci.doneC w hw))
  have e2 : (fun j => (s.st.shown j).bind (fun c => if c.rid.bid ∈ ids then none else some c)) = s.st.shown := by
    funext j
    cases hc : s.st.shown j with
    | none => rfl
    | some c => simp [hsh j c hc]
  rw [e1, e2]

/-- **No effect sees a change of a batch that is not committed** (async.batch.effects,
  async.fork.speculative). Let `b` be an open batch, with or without pending work, or a fork. No run of any
  reaction so far, before and after `b` was created, had a write of `b` among the committed writes; and
  every run is the one that the reaction would have made if everything that `b` made were erased from the
  state: it read the same values, and did the same. -/
theorem effects_wait {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : XLoop Q x) {b : Batch V} (hb : Live x.t.s b) {r : Rec V}
    (hr : .run r ∈ x.log) :
    (∀ w ∈ b.ws, w ∉ r.s.st.done) ∧
      (Q.rx r.i).body.run (wo Q { r.s with st := erase b.ids r.s.st } r.pc) = some (r.deps, r.sig, r.val) := by
  obtain ⟨h1, _, t0, h3, h4, h5⟩ := (xloop_inv h).rcd r hr
  have i := Pkg08Async03.floop_inv hQ.comp (Pkg08Async05.tloop_floop (xloop_t h))
  have i0 := Pkg08Async03.floop_inv hQ.comp (Pkg08Async05.tloop_floop h3)
  obtain ⟨g1, g2, _, _⟩ := Pkg08Async03.live_ids i hb
  constructor
  · intro w hw hd
    rw [h4] at hd
    exact (Pkg08Async03.batch_wait hQ.comp (Pkg08Async05.tloop_floop (xloop_t h)) hb).1 w hw ((tlater_keep hQ.comp h5).1 w hd)
  · rw [h4, erase_eq i0 (fun n hn => ⟨(g2 n hn).1, fun hc => (g2 n hn).2 (tlater_cmtd hQ.comp h5 hc)⟩), ← h4]
    exact h1

/-- **Every effect of content that shows is up to date** (async.batch.effects,
  async.pending.effects-deferred). After every operation, so also after a commit and when a boundary shows its
  content, every reaction of content that shows, and that is not destroyed, has run; its last run read
  the current values and did what the reaction does for them. This does not depend on boundaries that
  still show their `pending` snippet. -/
theorem effects_current {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : XLoop Q x) {i : Nat} (hi : i < Q.nR)
    (hd : x.dead i = false) (hU : (Q.rx i).unit ∈ x.t.s.st.rev) :
    ∃ c, x.cur i = some c ∧ .run c ∈ x.log ∧ (Q.rx i).body.run (wo Q x.t.s x.pc) = some (c.deps, c.sig, c.val) := by
  have hB : Base Q.P.A x.t.s.st := (Pkg08Async03.floop_inv hQ.comp (Pkg08Async05.tloop_floop (xloop_t h))).inv.base
  have hm : mayRun Q x i = true := by simp [mayRun, hd, hU]
  have := xloop_fresh h i hi hm
  have hb := body_total hQ hB x.pc hU
  unfold Idle at this
  split at this
  · rename_i c hc
    obtain ⟨g1, g2⟩ := (xloop_inv h).cur i c hc
    refine ⟨c, hc, g2, ?_⟩
    rcases this with h1 | h1
    · have := ((xloop_inv h).rcd c g2).1
      rw [g1] at this
      exact run_cons this (consR_iff.1 h1)
    · rw [h1] at hb; cases hb
  · rw [created_shown hQ hB hU] at this
    rcases this with h1 | h1
    · cases h1
    · rw [h1] at hb; cases hb

/-- **An effect runs again when a value that it read has changed** (async.batch.effects,
  async.effect-pending.reactive). Let `c` be the last run of a reaction of shown content in `x`, and `x'` any
  later state, for example after the input that commits a batch. If the current value of a key that `c`
  read is another one in `x'`, the reaction has run again since `x`, and its last run read the current
  values. -/
theorem changed_runs {Q : Prog V} (hQ : Q.WF) {x x' : XSt V} (h : XLoop Q x) (l : XLater Q x x') {i : Nat} (hi : i < Q.nR)
    (hd : x'.dead i = false) (hU : (Q.rx i).unit ∈ x'.t.s.st.rev) {c : Rec V} (hc : x.cur i = some c)
    {q : RKey × V} (hq : q ∈ c.deps) (hne : wo Q x'.t.s x'.pc q.1 ≠ some q.2) :
    ∃ r, .run r ∈ x'.log ∧ .run r ∉ x.log ∧ r.i = i ∧ c.gen < r.gen ∧
      (Q.rx i).body.run (wo Q x'.t.s x'.pc) = some (r.deps, r.sig, r.val) := by
  have h' := xlater_loop h l
  obtain ⟨r, h1, h2, h3⟩ := effects_current hQ h' hi hd hU
  obtain ⟨g1, g2⟩ := (xloop_inv h).cur i c hc
  have hri := ((xloop_inv h').cur i r h1).1
  obtain ⟨r', e1, e2, e3⟩ := (xloop_inv h').run c (xlater_log l _ g2)
  rw [g1, h1] at e1; cases e1
  have hlt : c.gen < r.gen := by
    rcases Nat.lt_or_eq_of_le e2 with h | h
    · exact h
    · have := e3 h; subst this
      exact absurd (run_deps h3 q hq) hne
  refine ⟨r, h2, fun hx => ?_, hri, hlt, h3⟩
  obtain ⟨c', f1, f2, _⟩ := (xloop_inv h).run r hx
  rw [hri, hc] at f1; cases f1; omega

/-! ## async.pending.effects-deferred -/

/-- **An `$effect` runs only when the content that creates it is shown** (async.pending.effects-deferred):
  at the time of every run, the content of the nearest boundary with a `pending` snippet around the
  effect was shown, and so was that of all such boundaries around it. -/
theorem deferred_waits {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : XLoop Q x) {r : Rec V} (hr : .run r ∈ x.log)
    (hk : (Q.rx r.i).kind.deferred = true) : ∀ U, AncU Q.P.A U (Q.rx r.i).unit → U ∈ r.s.st.rev := by
  obtain ⟨_, h2, t0, h3, h4, _⟩ := (xloop_inv h).rcd r hr
  have hB : Base Q.P.A r.s.st := by
    rw [h4]; exact (Pkg08Async03.floop_inv hQ.comp (Pkg08Async05.tloop_floop h3)).inv.base
  exact fun U hU => anc_rev hB hU (h2 hk)

/-- While a boundary shows its `pending` snippet, no `$effect` created inside its content has run
  (async.pending.effects-deferred). -/
theorem deferred_not_run {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : XLoop Q x) {i U : Nat} (hk : (Q.rx i).kind.deferred = true)
    (ha : AncU Q.P.A U (Q.rx i).unit) (hU : U ∉ x.t.s.st.rev) : ∀ r, .run r ∈ x.log → r.i ≠ i := by
  rintro r hr rfl
  obtain ⟨_, _, t0, _, h4, h5⟩ := (xloop_inv h).rcd r hr
  have := deferred_waits hQ h hr hk U ha
  rw [h4] at this
  exact hU (tlater_rev h5 U this)

/-! ## async.effect-pending.reactive -/

/-- **The readers of `$effect.pending()` see the count** (async.effect-pending.reactive): after the microtask
  that updates the counts, the last run of every reaction of shown content read, for every boundary,
  the number of its pending runs, directly and in the deriveds that it reads. -/
theorem pending_reader_current {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : XLoop Q x) {i : Nat} (hi : i < Q.nR)
    (hd : x.dead i = false) (hU : (Q.rx i).unit ∈ x.t.s.st.rev) :
    ∃ c, (tick Q x).cur i = some c ∧
      (Q.rx i).body.run (wo Q x.t.s (countNow Q x.t.s)) = some (c.deps, c.sig, c.val) ∧
      ∀ B v, (.pend B, v) ∈ c.deps → v = Q.num (countNow Q x.t.s B) := by
  obtain ⟨t1, t2, t3⟩ := foldl_t Q (order Q) { x with pc := countNow Q x.t.s }
  have ht : (tick Q x).t = x.t := t1
  have hp : (tick Q x).pc = countNow Q x.t.s := t2
  have hdd : (tick Q x).dead = x.dead := t3
  obtain ⟨c, h1, _, h3⟩ := effects_current hQ (XLoop.step h (.tick x)) hi (by rw [hdd]; exact hd) (by rw [ht]; exact hU)
  rw [ht, hp] at h3
  refine ⟨c, h1, h3, fun B v hv => ?_⟩
  have := run_deps h3 _ hv
  exact (Option.some.inj this).symm

/-- **A reader of `$effect.pending()` is updated when the count changes** (async.effect-pending.reactive): if the
  last run of a template expression, derived or effect of shown content read `$effect.pending()` of boundary
  `B`, or a derived `d` that reads it, and the count, or the value of the derived for the counts, is now
  another one, the reaction runs again in the microtask, with the new count. -/
theorem pending_reader_runs {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : XLoop Q x) {i : Nat} (hi : i < Q.nR)
    (hd : x.dead i = false) (hU : (Q.rx i).unit ∈ x.t.s.st.rev) {c : Rec V} (hc : x.cur i = some c)
    (hq : (∃ B v, (.pend B, v) ∈ c.deps ∧ v ≠ Q.num (countNow Q x.t.s B)) ∨
      ∃ d v, (.drv d, v) ∈ c.deps ∧ dval Q x.t.s (countNow Q x.t.s) d ≠ some v) :
    ∃ r, .run r ∈ (tick Q x).log ∧ .run r ∉ x.log ∧ r.i = i ∧ c.gen < r.gen ∧
      (Q.rx i).body.run (wo Q x.t.s (countNow Q x.t.s)) = some (r.deps, r.sig, r.val) := by
  obtain ⟨t1, t2, t3⟩ := foldl_t Q (order Q) { x with pc := countNow Q x.t.s }
  have ht : (tick Q x).t = x.t := t1
  have hp : (tick Q x).pc = countNow Q x.t.s := t2
  have hdd : (tick Q x).dead = x.dead := t3
  have key : ∃ q ∈ c.deps, wo Q (tick Q x).t.s (tick Q x).pc q.1 ≠ some q.2 := by
    rw [ht, hp]
    rcases hq with ⟨B, v, h1, h2⟩ | ⟨d, v, h1, h2⟩
    · exact ⟨_, h1, fun he => h2 (Option.some.inj he).symm⟩
    · exact ⟨_, h1, h2⟩
  obtain ⟨q, h1, h2⟩ := key
  have := changed_runs hQ h (XLater.step .refl (.tick x)) hi (by rw [hdd]; exact hd) (by rw [ht]; exact hU) hc h1 h2
  rw [ht, hp] at this
  exact this

/-! ## async.abort.effect -/

/-- **`getAbortSignal()` is usable in effects and deriveds** (async.abort.effect): a body that calls it goes on
  and ends like the body without the call, and the run is recorded as one that has a signal. -/
theorem signal_usable (po : RKey → Option V) (c : RP V) :
    (RP.signal c).run po = (c.run po).map (fun r => (r.1, true, r.2.2)) := rfl

/-- **The abort conditions of an effect or derived** (async.abort.effect): the signal that a run of a reaction
  requested is aborted if and only if the reaction has run again since, or has been destroyed. -/
theorem effect_signal_iff {Q : Prog V} {x : XSt V} (h : XLoop Q x) {r : Rec V} (hr : .run r ∈ x.log) (hs : r.sig = true) :
    .abort r.i r.gen ∈ x.log ↔ x.dead r.i = true ∨ ∃ r', .run r' ∈ x.log ∧ r'.i = r.i ∧ r.gen < r'.gen := by
  have li := xloop_inv h
  rw [li.ab]
  obtain ⟨c, h1, h2, h3⟩ := li.run r hr
  constructor
  · rintro ⟨_, _, _, _, _, h6 | ⟨c', h6, h7⟩⟩
    · exact .inl h6
    · rw [h1] at h6; cases h6
      obtain ⟨g1, g2⟩ := li.cur _ _ h1
      exact .inr ⟨c, g2, g1, by omega⟩
  · rintro (h6 | ⟨r', h6, h7, h8⟩)
    · exact ⟨r, hr, rfl, rfl, hs, .inl h6⟩
    · obtain ⟨c', g1, g2, _⟩ := li.run r' h6
      rw [h7, h1] at g1; cases g1
      exact ⟨r, hr, rfl, rfl, hs, .inr ⟨c, h1, by omega⟩⟩

/-- **Updates, settlements and forks that commit nothing do not abort the signal of an effect**
  (async.abort.effect, async.abort.fork-speculative): while no batch is committed, the signal of the last
  run of a reaction of shown content that does not read `$effect.pending()` is not aborted, unless the reaction
  is destroyed. -/
theorem speculative_keeps_signal {Q : Prog V} (hQ : Q.WF) {x x' : XSt V} (h : XLoop Q x) (l : XLater Q x x')
    (hc : commitsOf x'.t.s.st.log = commitsOf x.t.s.st.log) {i : Nat} (hi : i < Q.nR) (hU : (Q.rx i).unit ∈ x.t.s.st.rev)
    (hf : CountFree Q i) {c : Rec V} (hcur : x.cur i = some c) (hd : x'.dead i = false) : .abort i c.gen ∉ x'.log := by
  intro hm
  have he := (no_commit_no_run hQ h l hc hi hU hf).2 hd
  have : XEv.abort i c.gen ∈ evs x i := he ▸ mem_evs.2 ⟨hm, rfl⟩
  obtain ⟨r, h1, h2, h3, _, h5⟩ := ((xloop_inv h).ab i c.gen).1 (mem_evs.1 this).1
  rcases h5 with h5 | ⟨c', h5, h6⟩
  · -- a destroyed reaction stays destroyed
    have : ∀ {y}, XLater Q x y → y.dead i = true := by
      intro y l
      induction l with
      | refl => exact h5
      | step _ o ih =>
        cases o with
        | op _ => exact (congrFun (foldl_t Q _ _).2.2 i).trans ih
        | tick => exact (congrFun (foldl_t Q _ _).2.2 i).trans ih
        | destroy is => simp [destroy, ih]
    rw [this l] at hd; cases hd
  · rw [hcur] at h5; cases h5; exact h6 rfl

/-- Every signal that is replaced is aborted before the run that replaces it starts. -/
def Before (l : List (XEv V)) : Prop :=
  ∀ l1 r l2, l = l1 ++ .run r :: l2 → ∀ r0, .run r0 ∈ l1 → r0.i = r.i → r0.sig = true → .abort r0.i r0.gen ∈ l1

theorem before_append {l m : List (XEv V)} (h : Before l) (hm : ∀ r, .run r ∉ m) : Before (l ++ m) := by
  intro l1 r l2 he r0 h0 hi hs
  rcases List.append_eq_append_iff.1 he with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact absurd (by rw [h2]; simp) (hm r)
  · cases a with
    | nil => exact absurd (by rw [List.nil_append] at h2; rw [← h2]; simp) (hm r)
    | cons e a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact h l1 r a (by rw [h1, h2.1]) r0 h0 hi hs

theorem fire_before {Q : Prog V} {x : XSt V} (h : LInv Q x) (hb : Before x.log) (i : Nat) : Before (fire Q x i).log := by
  unfold fire
  split
  · exact hb
  · intro l1 r l2 he r0 h0 hi hs
    have hb' := before_append hb (m := abortOf (x.cur i)) (fun r => run_not_abortOf)
    rcases List.eq_nil_or_concat l2 with rfl | ⟨l2, e, rfl⟩
    · obtain ⟨h1, h2⟩ := List.append_inj' he rfl
      simp only [List.cons.injEq, XEv.run.injEq, and_true] at h2
      rw [← h1] at h0 ⊢
      have hi' : r0.i = i := by rw [hi, ← h2]
      rcases List.mem_append.1 h0 with h0 | h0
      · obtain ⟨c, g1, g2, g3⟩ := h.run r0 h0
        by_cases hg : r0.gen = c.gen
        · have := g3 hg; subst this
          rw [hi'] at g1
          exact List.mem_append_right _ (mem_abortOf.2 ⟨r0, g1, hs, rfl, rfl⟩)
        · exact List.mem_append_left _ ((h.ab _ _).2 ⟨r0, h0, rfl, rfl, hs, .inr ⟨c, g1, fun h => hg h.symm⟩⟩)
      · exact absurd h0 run_not_abortOf
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at he
      exact hb' l1 r l2 (List.append_inj' he rfl).1 r0 h0 hi hs

theorem fold_before {Q : Prog V} : ∀ (l : List Nat) {x : XSt V}, LInv Q x → TLoop Q.P x.t → Before x.log →
    Before (l.foldl (visit Q) x).log
  | [], _, _, _, h => h
  | i :: l, x, h, ht, hb => by
    refine fold_before l (visit_inv h ht i) (by rw [(visit_t Q x i).1]; exact ht) ?_
    unfold visit
    repeat' split
    all_goals first
      | exact hb
      | exact fire_before h hb i

/-- **The signal is aborted before the next run** (async.abort.effect, async.abort.rerun): wherever the log
  has a run of a reaction, the signals of all its earlier runs have been aborted before it. -/
theorem abort_before_run {Q : Prog V} {x : XSt V} (h : XLoop Q x) : Before x.log := by
  induction h with
  | init =>
    exact fold_before (x := { t := mark Q.P (finit0 Q.P) [] }) _ ⟨by simp, by simp, by simp, by simp⟩ .init
      (by intro l1 r l2 he; simp at he)
  | step hl o ih =>
    have li := xloop_inv hl
    have ht := xloop_t hl
    cases o with
    | op o => exact fold_before _ (linv_move li _ (.step .refl o)) (Pkg08Async05.top_loop o).2 ih
    | tick => exact fold_before _ (linv_move li _ .refl) ht ih
    | destroy is =>
      refine before_append ih (fun r hr => ?_)
      simp only [List.mem_flatten, List.mem_map] at hr
      obtain ⟨_, ⟨_, _, rfl⟩, h1⟩ := hr
      exact run_not_abortOf h1

/-- **The abort conditions of a synchronous derived that async expressions read** (async.abort.effect,
  async.abort.rerun, async.abort.fork-speculative, async.abort.fork-commit). Such a derived is an expression `j`
  with `Q.syn j`, evaluated in the views of batches and forks; the statement holds for it as for every other
  expression of the machine. `SigSync` is a restriction: it excludes the deriveds that call `getAbortSignal()` and read
  an async derived. For every later state and evaluation `y` that requested a signal: the signal is aborted exactly when the evaluation is no longer current;
  and what aborts it is an evaluation that replaces it, or the end of its fork. -/
theorem derived_signal {Q : Prog V} (hQ : Q.WF) (hs : SigSync Q.P) {x0 x : XSt V} (h0 : XLoop Q x0) (l : XLater Q x0 x)
    {y : Rid} (hy : Evl x0.t.s y) (hsg : Q.P.A.sig y.expr = true) :
    (Ab x.t y ↔ ¬ Current x.t.s y) ∧
      ∀ x', XOp Q x x' → ¬ Ab x.t y → Ab x'.t y →
        Pkg08Async05.Repl x'.t.s y ∨ (∃ f ∈ x.t.s.forks, f.id = y.bid) ∧ ∀ f ∈ x'.t.s.forks, f.id ≠ y.bid := by
  refine ⟨Pkg08Async05.aborted_iff hQ.comp hs (xloop_t h0) hy hsg (xlater_t l), fun x' o hn ha => ?_⟩
  rcases xop_t o with h1 | h1
  · rw [h1] at ha; exact absurd ha hn
  · exact Pkg08Async05.abort_cause hQ.comp hs h1 hsg hn ha

end

end SvelteAsync.Full.Pkg08Async06
