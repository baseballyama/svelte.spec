/-
  Annex D.9 (SvelteAsync), the extended model: the theorems (sec-annex-d-async-full-theorems).
-/
import SvelteAsync.FullInvariants

namespace SvelteAsync.Full

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## What an operation changes -/

/-- `st'` follows `st`: the log grows, units that show their content keep showing it, and unless a
  commit or a reveal is logged, the real world and the shown units are unchanged
  (sec-annex-d-async-full-theorems). -/
def Follows (st st' : St V) : Prop :=
  (∃ ext, st'.log = st.log ++ ext ∧ ((∀ ids, Ev.commit ids ∉ ext) → (∀ B, Ev.reveal B ∉ ext) →
      st'.done = st.done ∧ st'.shown = st.shown ∧ st'.rev = st.rev)) ∧
    ∀ B ∈ st.rev, B ∈ st'.rev

theorem Follows.refl (st : St V) : Follows st st :=
  ⟨⟨[], by simp, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, fun _ h => h⟩

theorem Follows.trans {s1 s2 s3 : St V} (h1 : Follows s1 s2) (h2 : Follows s2 s3) : Follows s1 s3 := by
  obtain ⟨⟨e1, he1, hf1⟩, hr1⟩ := h1
  obtain ⟨⟨e2, he2, hf2⟩, hr2⟩ := h2
  refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc], ?_⟩, fun B hB => hr2 B (hr1 B hB)⟩
  intro hc hrv
  obtain ⟨a1, a2, a3⟩ := hf1 (fun ids h => hc ids (List.mem_append_left _ h)) (fun B h => hrv B (List.mem_append_left _ h))
  obtain ⟨b1, b2, b3⟩ := hf2 (fun ids h => hc ids (List.mem_append_right _ h)) (fun B h => hrv B (List.mem_append_right _ h))
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

theorem follows_quiet {st st' : St V} (ext : List Ev) (hl : st'.log = st.log ++ ext) (hd : st'.done = st.done)
    (hs : st'.shown = st.shown) (hr : st'.rev = st.rev) : Follows st st' :=
  ⟨⟨ext, hl, fun _ _ => ⟨hd, hs, hr⟩⟩, fun _ hB => hr ▸ hB⟩

theorem follows_revalAll (A : App V) (st : St V) : Follows st (revalAll A st) :=
  follows_quiet (((st.bs.map (revalB A st)).map Prod.snd).flatten ++ (revalH A st).2.2)
    (by simp only [revalAll, List.append_assoc]) rfl rfl rfl

theorem follows_commitB (st : St V) (c : Batch V) : Follows st (commitB st c) :=
  ⟨⟨[.commit c.ids], rfl, fun hc _ => absurd (List.mem_singleton_self _) (hc c.ids)⟩, fun _ h => h⟩

theorem follows_mergeSt (A : App V) (st : St V) (a c : Batch V) : Follows st (mergeSt A st a c) :=
  follows_quiet _ rfl rfl rfl rfl

theorem follows_revealB (A : App V) (st : St V) (B : Nat) : Follows st (revealB A st B) :=
  ⟨⟨[.reveal B], rfl, fun _ hr => absurd (List.mem_singleton_self _) (hr B)⟩, fun _ h => List.mem_cons_of_mem _ h⟩

theorem follows_pre (st : St V) (e : Event V) : Follows st (pre st e) := by
  cases e with
  | update t ws =>
    simp only [pre]
    split
    · exact follows_quiet [] (by simp [addBatch]) rfl rfl rfl
    · exact Follows.refl st
  | resolve r v =>
    simp only [pre]
    split
    · exact follows_quiet [.settle r] rfl rfl rfl rfl
    · exact Follows.refl st

theorem follows_advance (A : App V) {st st' : St V} (he : advance A st = some st') : Follows st st' := by
  unfold advance at he
  split at he
  · cases he; exact (follows_mergeSt A _ _ _).trans (follows_revalAll A _)
  · split at he
    · cases he
      split
      · exact (follows_mergeSt A _ _ _).trans (follows_revalAll A _)
      · exact (follows_commitB _ _).trans (follows_revalAll A _)
    · split at he
      · cases he; exact (follows_revealB A _ _).trans (follows_revalAll A _)
      · cases he

theorem follows_stab (A : App V) : ∀ (n : Nat) (st : St V), Follows st (stab A n st)
  | 0, st => Follows.refl st
  | n + 1, st => by
    simp only [stab]
    cases he : advance A st with
    | none => exact Follows.refl st
    | some st' => exact (follows_advance A he).trans (follows_stab A n st')

theorem follows_step (A : App V) (st : St V) (e : Event V) : Follows st (step A st e) :=
  ((follows_pre st e).trans (follows_revalAll A _)).trans (follows_stab A _ _)

/-! ## No torn reads -/

/-- **No torn reads, with async deriveds and boundaries** (async.batch.atomic, async.batch.wait,
  async.derived.value, async.derived.rerun, async.expr.context-restored,
  sec-createboundarycontent). In every reachable state, the DOM is absent exactly while the root
  content does not show; and every async expression or async derived whose unit shows its content
  has a committed value computed by a run whose request read the committed values of the signals
  and of the async signals it read, so that its request is the request evaluated in the real
  world. Async deriveds read by later expressions are part of the real world: a chain of `await`s
  never shows a value computed from an async value that is not shown. -/
theorem full_no_torn_reads {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    (dom A st = none ↔ 0 ∉ st.rev) ∧
    ∀ j < A.nA, A.pb j ∈ st.rev → ∃ c, st.shown j = some c ∧ (∀ q ∈ c.deps, K A st q.1 = q.2) ∧
      (A.req j).run (fun k => some (K A st k)) = some (c.deps, c.req) ∧ c.req = (A.req j).eval (K A st) := by
  have I := (reach_inv hA h).base
  refine ⟨by unfold dom; split <;> simp_all, ?_⟩
  intro j hj hact
  obtain ⟨c, hc, hcc⟩ := I.coh j hj hact
  have hdeps : ∀ q ∈ c.deps, K A st q.1 = q.2 := by
    intro q hq
    have := (cons_iff _ _).1 hcc q hq
    simpa using this
  obtain ⟨_, _, po, hpo⟩ := I.shownWF j c hc
  have hrun := KProg.run_cons (po' := fun k => some (K A st k)) hpo (fun q hq => by simp [hdeps q hq])
  exact ⟨c, hc, hdeps, hrun, KProg.run_total_eq hrun⟩

/-- **The root content waits** (async.initial.root-waits): once the DOM is present, every async
  expression and async derived of the root unit has a committed value. -/
theorem full_root_waits {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) (hd : dom A st ≠ none) :
    ∀ j < A.nA, A.pb j = 0 → (st.shown j).isSome = true := by
  intro j hj hp
  have h0 : 0 ∈ st.rev := by
    by_cases hn : 0 ∈ st.rev
    · exact hn
    · exact absurd ((full_no_torn_reads hA h).1.2 hn) hd
  obtain ⟨c, hc, _⟩ := (full_no_torn_reads hA h).2 j hj (hp ▸ h0)
  simp [hc]

/-! ## The DOM -/

theorem curU_rev {st : St V} {stk : List (Nat × Nat)} (hs : ∀ f ∈ stk, f.1 ∈ st.rev) (h0 : 0 ∈ st.rev) :
    curU stk ∈ st.rev := by
  cases stk with
  | nil => exact h0
  | cons f _ => exact hs f (by simp)

theorem frames_tail {st : St V} {stk : List (Nat × Nat)} (hs : ∀ f ∈ stk, f.1 ∈ st.rev) :
    ∀ f ∈ stk.tail, f.1 ∈ st.rev := by
  cases stk with
  | nil => simp
  | cons _ _ => exact fun f hf => hs f (List.mem_cons_of_mem _ hf)

/-- The rendering of a template consistent with the program, from a position at depth `n` inside
  skipped content (the frames `top`) and with the frames `stk` of units that show their content:
  evaluating with the real world gives the same tokens as evaluating with its partial oracle, and
  no value is missing. -/
theorem render_coh {A : App V} {st : St V} (I : Base A st) (h0 : 0 ∈ st.rev) :
    ∀ (ts : List (Tok V)) (n : Nat) (top stk : List (Nat × Nat)), top.length = n →
      (∀ f ∈ stk, f.1 ∈ st.rev) → A.TmplOK (top ++ stk) ts →
      renderT A.snip (K A st) (fun j => (st.shown j).map (·.val)) (fun B => decide (B ∈ st.rev)) ts n =
        renderO A.snip (PK A st) (fun B => decide (B ∈ st.rev)) ts n ∧
      DTok.val none ∉ renderT A.snip (K A st) (fun j => (st.shown j).map (·.val))
        (fun B => decide (B ∈ st.rev)) ts n
  | [], _, _, _, _, _, _ => by simp [renderT, renderO]
  | t :: ts, n + 1, top, stk, hl, hs, hT => by
    obtain ⟨f, top', rfl⟩ : ∃ f top', top = f :: top' := by
      cases top with
      | nil => simp at hl
      | cons f top' => exact ⟨f, top', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    cases t with
    | tag p =>
      simp only [renderT, renderO]
      exact render_coh I h0 ts (n + 1) (f :: top') stk (by simp [hl]) hs hT.2
    | aexp j =>
      simp only [renderT, renderO]
      exact render_coh I h0 ts (n + 1) (f :: top') stk (by simp [hl]) hs hT.2.2.2
    | openE m =>
      simp only [renderT, renderO]
      exact render_coh I h0 ts (n + 2) (_ :: f :: top') stk (by simp [hl]) hs hT
    | openB B =>
      simp only [renderT, renderO]
      exact render_coh I h0 ts (n + 2) (_ :: f :: top') stk (by simp [hl]) hs hT.2.2.2
    | closeE =>
      simp only [renderT, renderO]
      exact render_coh I h0 ts n top' stk hl hs hT
    | closeB =>
      simp only [renderT, renderO]
      exact render_coh I h0 ts n top' stk hl hs hT
  | t :: ts, 0, top, stk, hl, hs, hT => by
    obtain rfl : top = [] := List.eq_nil_of_length_eq_zero hl
    simp only [List.nil_append] at hT
    have hu := curU_rev hs h0
    cases t with
    | tag p =>
      obtain ⟨hR, hT⟩ := hT
      have hag : ∀ key, (∀ k, key = .asy k → k < A.nA ∧ AncU A (A.pb k) (curU stk)) →
          PK A st key = some (K A st key) := by
        intro key hk
        cases key with
        | sig x => rfl
        | asy k =>
          obtain ⟨hkn, hanc⟩ := hk k rfl
          obtain ⟨c, hc, _⟩ := I.coh k hkn (anc_in_rev I.revTop hanc hu)
          simp [PK, K, hc]
      obtain ⟨d, hd⟩ := KProg.run_of_agree hR hag
      obtain ⟨ih1, ih2⟩ := render_coh I h0 ts 0 [] stk rfl hs hT
      refine ⟨by simp only [renderT, renderO, hd, Option.map_some, ih1], ?_⟩
      simp only [renderT, List.mem_cons, not_or]
      exact ⟨by simp, ih2⟩
    | aexp j =>
      obtain ⟨hj, hpb, _, hT⟩ := hT
      obtain ⟨c, hc, _⟩ := I.coh j hj (hpb ▸ hu)
      obtain ⟨ih1, ih2⟩ := render_coh I h0 ts 0 [] stk rfl hs hT
      refine ⟨by simp only [renderT, renderO, PK, hc, Option.map_some, ih1], ?_⟩
      simp only [renderT, hc, Option.map_some, List.mem_cons, not_or]
      exact ⟨by simp, ih2⟩
    | openE m =>
      obtain ⟨ih1, ih2⟩ := render_coh I h0 ts 0 [] _ rfl
        (fun f hf => by
          simp only [List.mem_cons] at hf
          rcases hf with rfl | hf
          · exact hu
          · exact hs f hf) hT
      refine ⟨by simp only [renderT, renderO, ih1], ?_⟩
      simp only [renderT, List.mem_cons, not_or]
      exact ⟨by simp, ih2⟩
    | closeE =>
      obtain ⟨ih1, ih2⟩ := render_coh I h0 ts 0 [] _ rfl (frames_tail hs) hT
      refine ⟨by simp only [renderT, renderO, ih1], ?_⟩
      simp only [renderT, List.mem_cons, not_or]
      exact ⟨by simp, ih2⟩
    | closeB =>
      obtain ⟨ih1, ih2⟩ := render_coh I h0 ts 0 [] _ rfl (frames_tail hs) hT
      simp only [renderT, renderO]
      exact ⟨ih1, ih2⟩
    | openB B =>
      obtain ⟨_, _, _, hT⟩ := hT
      by_cases hp : (A.snip B && !decide (B ∈ st.rev)) = true
      · obtain ⟨ih1, ih2⟩ := render_coh I h0 ts 1 [_] stk rfl hs hT
        refine ⟨by simp only [renderT, renderO, hp, ↓reduceIte, ih1], ?_⟩
        simp only [renderT, hp, ↓reduceIte, List.mem_cons, not_or]
        exact ⟨by simp, ih2⟩
      · have hp' : (A.snip B && !decide (B ∈ st.rev)) = false := by simpa using hp
        have hfr : (if A.snip B then B else curU stk) ∈ st.rev := by
          cases hsn : A.snip B
          · simpa using hu
          · simp only [hsn, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_false] at hp'
            simpa using hp'
        obtain ⟨ih1, ih2⟩ := render_coh I h0 ts 0 [] _ rfl
          (fun f hf => by
            simp only [List.mem_cons] at hf
            rcases hf with rfl | hf
            · exact hfr
            · exact hs f hf) hT
        simp only [renderT, renderO, hp', Bool.false_eq_true, ↓reduceIte]
        exact ⟨ih1, ih2⟩

/-- **The DOM shows one state, with no missing value** (async.batch.atomic, async.batch.wait,
  async.initial.root-waits, async.pending.initial, sec-async-template-instantiation,
  sec-createboundarycontent). In every reachable state, when the DOM is present, it is the template
  rendered with the partial oracle of the real world (`PK`: committed source values, deriveds
  computed from them, committed values of async expressions and async deriveds), and no text of
  it lacks a value: every expression tag and every await expression shown, in the root content and
  in every boundary that shows its content, has its value in that one state (the template is
  consistent with the program, `App.TmplOK`). Together with `full_no_torn_reads`, every value
  shown by an await expression is the outcome of a request evaluated in that same state. -/
theorem full_dom_coherent {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {d : List (DTok V)}
    (hd : dom A st = some d) :
    d = renderO A.snip (PK A st) (fun B => decide (B ∈ st.rev)) A.tmpl 0 ∧ DTok.val none ∉ d := by
  have I := (reach_inv hA h).base
  have h0 : 0 ∈ st.rev := by
    by_cases h0 : 0 ∈ st.rev
    · exact h0
    · simp [dom, h0] at hd
  simp only [dom, h0, ↓reduceIte, Option.some.injEq] at hd
  subst hd
  exact render_coh I h0 A.tmpl 0 [] [] rfl (by simp) hA.tmpl

/-- **Updates wait, and the DOM changes only at a commit or a reveal** (async.batch.wait,
  async.batch.effects, async.pending.not-for-updates). An input appends to the log; if it logs no
  commit and no reveal, the real world, the committed values, the units that show their content
  and therefore the DOM are unchanged. A unit that shows its content keeps showing it: its
  `pending` snippet is never shown again. -/
theorem full_step_wait (A : App V) (st : St V) (e : Event V) :
    (∃ ext, (step A st e).log = st.log ++ ext ∧ ((∀ ids, Ev.commit ids ∉ ext) → (∀ B, Ev.reveal B ∉ ext) →
      (step A st e).done = st.done ∧ (step A st e).shown = st.shown ∧ (step A st e).rev = st.rev ∧
      dom A (step A st e) = dom A st)) ∧
    ∀ B ∈ st.rev, B ∈ (step A st e).rev := by
  obtain ⟨⟨ext, hl, hf⟩, hr⟩ := follows_step A st e
  refine ⟨⟨ext, hl, fun hc hrv => ?_⟩, hr⟩
  obtain ⟨h1, h2, h3⟩ := hf hc hrv
  refine ⟨h1, h2, h3, ?_⟩
  have hK : K A (step A st e) = K A st := by
    funext k; cases k <;> simp [K, sigma, h1, h2]
  unfold dom
  rw [hK, h2, h3]

/-! ## Units and their `pending` snippets -/

/-- **A unit waits for its own work** (async.pending.initial, async.initial.root-waits): a unit
  that does not show its content while the unit that encloses it does (for the root: always)
  has an async expression of its own whose held run is pending or blocked. -/
theorem full_unit_waits {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {B : Nat} (hB : B < A.nB)
    (hu : A.unit B = true) (hr : B ∉ st.rev) (hp : B = 0 ∨ A.rpar B ∈ st.rev) :
    ∃ j < A.nA, A.pb j = B ∧ ∃ r, ownRun st.held j = some r ∧ r.out = none := by
  have I := reach_inv hA h
  have hrb := I.noReady.2.2 B hB
  simp only [readyB, ownDone, hB, hu, hr, decide_true, Bool.true_and, decide_false, Bool.not_false,
    Bool.and_eq_false_iff, List.all_eq_false, List.mem_range] at hrb
  rcases hrb with hrb | ⟨j, hj, hx⟩
  · rcases hp with hp | hp <;> simp_all
  · simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_or,
      Decidable.not_not] at hx
    obtain ⟨hpb, hx⟩ := hx
    obtain ⟨r, hr', _⟩ := I.validH j hj (hpb ▸ hr)
    rw [hr'] at hx
    exact ⟨j, hj, hpb, r, hr', by simpa using hx⟩

/-- **The nearest unit** (async.pending.nearest, sec-createboundarycontent step 5): a unit shows its
  content as soon as the unit that encloses it does and the held runs of its own async expressions
  have settled; the work of the units it encloses does not delay it. -/
theorem full_unit_shows {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {B : Nat} (hB : B < A.nB)
    (hu : A.unit B = true) (hp : B = 0 ∨ A.rpar B ∈ st.rev)
    (hown : ∀ j < A.nA, A.pb j = B → ∃ r, ownRun st.held j = some r ∧ r.out.isSome = true) : B ∈ st.rev := by
  by_cases hr : B ∈ st.rev
  · exact hr
  exfalso
  obtain ⟨j, hj, hpb, r, hr', hout⟩ := full_unit_waits hA h hB hu hr hp
  obtain ⟨r', hr'', ho⟩ := hown j hj hpb
  rw [hr'] at hr''
  cases hr''
  simp [hout] at ho

/-- **The `pending` snippet only if there is pending work** (async.pending.only-if-pending): a unit
  such that neither it nor any unit that encloses it has an async expression of its own shows its
  content in every reachable state, in particular right after mounting. -/
theorem full_only_if_pending {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ B, B < A.nB → A.unit B = true → (∀ U, AncU A U B → ∀ j < A.nA, A.pb j ≠ U) → B ∈ st.rev := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro hB hu hno
    apply full_unit_shows hA h hB hu
    · by_cases h0 : B = 0
      · exact .inl h0
      · right
        have hlt := hA.rpar_lt B h0
        exact ih _ hlt (by omega) (hA.rpar_unit B) (fun U hU => hno U (.up h0 hU))
    · intro j hj hpb
      exact absurd hpb (hno B (.refl B) j hj)

/-- **Blocked only by a pending async value that the evaluation reads** (async.derived.independent,
  async.expr.concurrent, sec-createasyncexpression step 2): in every reachable state, a run of a
  batch is blocked only if its request, evaluated in the view of the batch, reads the async signal
  of an earlier async expression or async derived `k` that has no value there, and `k` has a
  pending or blocked run in the same batch. An evaluation therefore never waits for an async
  expression that it does not read: expressions that do not read each other are evaluated at
  once. -/
theorem full_blocked_waits {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.blk = true →
      ∃ k < r.rid.expr, (A.req r.rid.expr).waitsOn (bO A st (view A st b) b) = some (.asy k) ∧
        ∃ r', ownRun b.runs k = some r' ∧ r'.out = none := by
  have I := reach_inv hA h
  intro b hb r hr hbl
  have hown := ownRun_of_nodup (I.base.nd b hb) hr
  have hok := I.valid b hb r.rid.expr (I.base.act b hb r hr).1 (I.base.act b hb r hr).2
  rw [hown] at hok
  have hok := hok.1
  simp only [okRun, hbl, ↓reduceIte, Option.isNone_iff_eq_none] at hok
  obtain ⟨key, hw, hP, hn⟩ := KProg.waitsOn_of_run_none (hA.reads r.rid.expr) hok
  cases key with
  | sig x => simp [bO] at hn
  | asy k =>
    obtain ⟨hk, hanc⟩ := hP k rfl
    refine ⟨k, hk, hw, ?_⟩
    simp only [bO] at hn
    cases hrk : ownRun b.runs k with
    | some r' => rw [hrk] at hn; exact ⟨r', rfl, hn⟩
    | none =>
      rw [hrk] at hn
      have hact := anc_in_rev I.base.revTop hanc (I.base.act b hb r hr).2
      obtain ⟨c, hc, _⟩ := I.base.coh k (by have := (I.base.act b hb r hr).1; omega) hact
      simp [hc] at hn

/-- **A batch with pending work is not committed** (async.batch.commit, sec-commitbatch step 4):
  every open batch has a pending or blocked run; a batch whose work is done has been committed or
  merged into an earlier batch. -/
theorem full_pending_or_committed {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ b ∈ st.bs, ∃ r ∈ b.runs, r.out = none := by
  intro b hb
  have := (reach_inv hA h).noReady.2.1 b hb
  simp only [ready, List.all_eq_false, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at this
  exact this

/-- **The immediate merge of step 3 of CommitBatch** (async.abort.discard-outcome,
  sec-commitbatch step 3): in every reachable state, no open batch has a started run of an
  expression that calls `getAbortSignal()` while an earlier open batch included in its view also
  has one: the later evaluation replaced the earlier one, and the later batch was merged into the
  earlier one at once. -/
theorem full_no_conflict {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ b ∈ st.bs, ∀ a ∈ st.bs, earlier b a = true → ∀ j < A.nA, A.sig j = true →
      ¬(startedIn a.runs j = true ∧ startedIn b.runs j = true) := by
  intro b hb a ha he j hj hs ⟨h1, h2⟩
  have := findConflict_none (reach_inv hA h).noReady.1 b hb a ha
  simp only [conflict, he, Bool.true_and, List.any_eq_false, List.mem_range] at this
  exact this j hj (by simp [hs, h1, h2])

/-- **Abort signals are those of expressions that request them** (sec-getabortsignal): every abort
  event of the log is the abort of a run of an expression that calls `getAbortSignal()`. -/
theorem full_abort_sig {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ r, Ev.abort r ∈ st.log → A.sig r.expr = true :=
  (reach_inv hA h).base.abortSig

/-! ## Obsolete outcomes -/

theorem revalB_id {A : App V} {st : St V} (hV : Valid A st) {b : Batch V}
    (hb : b ∈ st.bs) : revalB A st b = (b, []) := by
  unfold revalB
  generalize hs : view A st b = s
  generalize hso : ownView A st b = sOwn
  have hok : ∀ j < A.nA, okJ A st s sOwn b j := fun j hj => hs ▸ hso ▸ hV b hb j hj
  suffices hgen : ∀ (l : List Nat), (∀ j ∈ l, j < A.nA) → ∀ e : List Ev,
      l.foldl (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b, e) = (b, e) by
    exact hgen _ (fun j hj => List.mem_range.1 hj) []
  intro l
  induction l with
  | nil => intro _ e; rfl
  | cons j l ih =>
    intro hl e
    simp only [List.foldl]
    have hj : revalJ A st s sOwn b j = (b, []) := by
      have hokj := hok j (hl j (by simp))
      unfold revalJ
      by_cases hact : A.pb j ∈ st.rev
      · have hokj := hokj hact
        simp only [hact, ↓reduceIte]
        cases hr : ownRun b.runs j with
        | some r =>
          rw [hr] at hokj
          obtain ⟨h1, h2⟩ := hokj
          cases hbk : r.blk
          · simp [h1, hbk]
          · simp [h1, hbk, h2 hbk]
        | none =>
          rw [hr] at hokj
          simp [hokj]
      · simp [hact]
    rw [hj, List.append_nil]
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) e

theorem revalH_id {A : App V} {st : St V} (hH : ValidH A st) : revalH A st = (st.held, st.hseq, []) := by
  unfold revalH
  suffices hgen : ∀ (l : List Nat), (∀ j ∈ l, j < A.nA) →
      l.foldl (revalHJ A st) (st.held, st.hseq, []) = (st.held, st.hseq, []) by
    exact hgen _ (fun j hj => List.mem_range.1 hj)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons j l ih =>
    intro hl
    simp only [List.foldl]
    have hj : revalHJ A st (st.held, st.hseq, []) j = (st.held, st.hseq, []) := by
      unfold revalHJ
      by_cases hact : A.pb j ∈ st.rev
      · simp [hact]
      · obtain ⟨r, hr, hok⟩ := hH j (hl j (by simp)) hact
        simp [hact, hr, hok]
    rw [hj]
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))

theorem revalAll_id {A : App V} {st : St V} (hV : Valid A st) (hH : ValidH A st) :
    revalAll A st = st := by
  have hbs : st.bs.map (revalB A st) = st.bs.map (fun b => (b, [])) :=
    List.map_congr_left (fun b hb => revalB_id hV hb)
  unfold revalAll
  simp only [hbs, revalH_id hH, List.map_map]
  have h1 : (Prod.fst ∘ fun b : Batch V => (b, ([] : List Ev))) = id := rfl
  have h2 : (Prod.snd ∘ fun b : Batch V => (b, ([] : List Ev))) = fun _ => [] := rfl
  have h3 : (st.bs.map (fun _ => ([] : List Ev))).flatten = [] := by
    induction st.bs with
    | nil => rfl
    | cons _ _ ih => simp
  rw [h1, h2, List.map_id, h3]
  simp only [List.append_nil]

/-- **Obsolete outcomes are ignored** (async.expr.destroyed, async.batch.supersede,
  async.abort.discard-outcome, sec-settlerun step 2): in a reachable state, the settlement of a
  promise whose run is not a started pending run leaves the state unchanged. -/
theorem full_obsolete_ignored {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) (r : Rid) (v : V)
    (hp : pendingRid st r = false) : step A st (.resolve r v) = st := by
  have I := reach_inv hA h
  have hpre : pre st (.resolve r v) = st := by simp [pre, hp]
  unfold step settle
  rw [hpre, revalAll_id I.valid I.validH]
  generalize measure A st = n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [stab]
    have : advance A st = none := by
      unfold advance
      rw [I.noReady.1]
      have h1 : st.bs.find? ready = none := List.find?_eq_none.2 (fun b hb => by simp [I.noReady.2.1 b hb])
      have h2 : (List.range A.nB).find? (readyB A st) = none :=
        List.find?_eq_none.2 (fun B hB => by simp [I.noReady.2.2 B (List.mem_range.1 hB)])
      simp [h1, h2]
    rw [this]

/-! ## `$effect.pending()` and progress -/

/-- **Blocked first evaluations** (async.script.sequential, sec-runscriptsteps,
  async.derived.independent, async.expr.concurrent): in every reachable state, a held run (content
  that does not show yet) is blocked only if an earlier step `k` of the script (a gate of the
  expression) has no value yet, or its request, evaluated in the real world, reads the async signal
  of an earlier `k` that has no value there; and `k` has a held run that is pending or blocked. -/
theorem full_held_blocked_waits {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ r ∈ st.held, r.blk = true →
      ∃ k < r.rid.expr, (k ∈ A.gate r.rid.expr ∨
          (A.req r.rid.expr).waitsOn (hO A st st.held) = some (.asy k)) ∧
        A.pb k ∉ st.rev ∧ ∃ r', ownRun st.held k = some r' ∧ r'.out = none := by
  have I := reach_inv hA h
  intro r hr hbl
  have hown := ownRun_of_nodup I.base.hnd hr
  have ⟨hjn, hjr⟩ := I.base.hact r hr
  obtain ⟨r0, hr0, hok⟩ := I.validH r.rid.expr hjn hjr
  rw [hown] at hr0
  cases hr0
  simp only [okHeld, hbl, ↓reduceIte, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff] at hok
  -- an async signal `k` read or waited for, without a value in the real world
  have key : ∃ k < r.rid.expr, (k ∈ A.gate r.rid.expr ∨
      (A.req r.rid.expr).waitsOn (hO A st st.held) = some (.asy k)) ∧ hO A st st.held (.asy k) = none := by
    rcases hok with hg | hrun
    · simp only [gateOk, List.all_eq_false, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at hg
      obtain ⟨g, hg, hn⟩ := hg
      exact ⟨g, (hA.gate _ g hg).1, .inl hg, hn⟩
    · simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hrun
      obtain ⟨key, hw, hP, hn⟩ := KProg.waitsOn_of_run_none (hA.reads r.rid.expr) hrun
      cases key with
      | sig x => simp [hO] at hn
      | asy k => exact ⟨k, (hP k rfl).1, .inr hw, hn⟩
  obtain ⟨k, hk, hwhy, hn⟩ := key
  have hkn : k < A.nA := by omega
  by_cases hkr : A.pb k ∈ st.rev
  · obtain ⟨c, hc, _⟩ := I.base.coh k hkn hkr
    simp [hO, hkr, hc] at hn
  · refine ⟨k, hk, hwhy, hkr, ?_⟩
    simp only [hO, hkr, ↓reduceIte] at hn
    cases hrk : ownRun st.held k with
    | some r' => rw [hrk] at hn; exact ⟨r', rfl, hn⟩
    | none =>
      obtain ⟨r', hr', _⟩ := I.validH k hkn hkr
      rw [hrk] at hr'; cases hr'

theorem sum_map_eq_zero {α : Type} (f : α → Nat) : ∀ (l : List α), (l.map f).sum = 0 → ∀ x ∈ l, f x = 0
  | [], _, x, hx => by simp at hx
  | y :: l, h, x, hx => by
    simp only [List.map_cons, List.sum_cons] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact sum_map_eq_zero f l (by omega) x hx

theorem pendingIn_zero {A : App V} {st : St V} (hz : ∀ B, pendingIn A st B = 0) :
    (∀ b ∈ st.bs, ∀ r ∈ b.runs, r.blk = false → r.out.isSome = true) ∧
      (∀ r ∈ st.held, r.blk = false → r.out.isSome = true) := by
  have key : ∀ (l : List (Run V)) (r : Run V), r ∈ l → r.blk = false →
      (l.filter (fun x => !x.blk && x.out.isNone && decide (A.nb x.rid.expr = A.nb r.rid.expr))).length = 0 →
      r.out.isSome = true := by
    intro l r hr hb hl
    have := List.filter_eq_nil_iff.1 (List.eq_nil_of_length_eq_zero hl) r hr
    simp only [hb, Bool.not_false, Bool.true_and, decide_true, Bool.and_true, Option.isNone_iff_eq_none] at this
    exact Option.isSome_iff_ne_none.2 this
  constructor
  · intro b hb r hr hbl
    have h0 := hz (A.nb r.rid.expr)
    simp only [pendingIn] at h0
    have hs := sum_map_eq_zero (fun b : Batch V => (b.runs.filter
      (fun x => !x.blk && x.out.isNone && decide (A.nb x.rid.expr = A.nb r.rid.expr))).length) _ (by omega) b hb
    exact key b.runs r hr hbl hs
  · intro r hr hbl
    have h0 := hz (A.nb r.rid.expr)
    simp only [pendingIn] at h0
    exact key st.held r hr hbl (by omega)

/-- **`$effect.pending()` and progress** (async.effect-pending.count, async.batch.commit,
  sec-createboundarycontent): in a reachable state where `$effect.pending()` is `0` in every
  boundary, no batch is open, every unit shows its content, nothing is held, and every async
  expression and async derived has a committed value. Equivalently, while a batch is open or a
  unit shows its `pending` snippet, the count of some boundary is positive: following the async
  values that blocked runs read (`full_blocked_waits`, `full_held_blocked_waits`) leads to a started
  run that is pending. The statement sums over all boundaries, so it does not depend on which
  boundary counts the run (`nb`). -/
theorem full_effect_pending_zero {A : App V} (hA : A.WF) {st : St V} (h : Reach A st)
    (hz : ∀ B, pendingIn A st B = 0) :
    st.bs = [] ∧ (∀ B < A.nB, A.unit B = true → B ∈ st.rev) ∧ st.held = [] ∧
      ∀ j < A.nA, (st.shown j).isSome = true := by
  have I := reach_inv hA h
  obtain ⟨hzb, hzh⟩ := pendingIn_zero hz
  -- every run of a batch has settled
  have hb : ∀ b ∈ st.bs, ∀ j, ∀ r, ownRun b.runs j = some r → r.out.isSome = true := by
    intro b hb j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro r hr
      have ⟨hm, he⟩ := ownRun_mem hr
      cases hbl : r.blk
      · exact hzb b hb r hm hbl
      · obtain ⟨k, hk, _, r', hr', ho⟩ := full_blocked_waits hA h b hb r hm hbl
        have := ih k (he ▸ hk) r' hr'
        simp [ho] at this
  have hbs : st.bs = [] := by
    cases hl : st.bs with
    | nil => rfl
    | cons b l =>
      have hbm : b ∈ st.bs := by rw [hl]; simp
      have := I.noReady.2.1 b hbm
      have hr : ready b = true := by
        simp only [ready, List.all_eq_true]
        intro r hr
        exact hb b hbm r.rid.expr r (ownRun_of_nodup (I.base.nd b hbm) hr)
      rw [hr] at this; cases this
  -- every held run has settled
  have hh : ∀ j, ∀ r, ownRun st.held j = some r → r.out.isSome = true := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro r hr
      have ⟨hm, he⟩ := ownRun_mem hr
      cases hbl : r.blk
      · exact hzh r hm hbl
      · obtain ⟨k, hk, _, _, r', hr', ho⟩ := full_held_blocked_waits hA h r hm hbl
        have := ih k (he ▸ hk) r' hr'
        simp [ho] at this
  have hrev : ∀ B < A.nB, A.unit B = true → B ∈ st.rev := by
    intro B
    induction B using Nat.strongRecOn with
    | ind B ih =>
      intro hB hu
      by_cases hBr : B ∈ st.rev
      · exact hBr
      apply full_unit_shows hA h hB hu
      · by_cases h0 : B = 0
        · exact .inl h0
        · exact .inr (ih _ (hA.rpar_lt B h0) (by have := hA.rpar_lt B h0; omega) (hA.rpar_unit B))
      · intro j hj hpb
        cases hr : ownRun st.held j with
        | none =>
          obtain ⟨r, hr', _⟩ := I.validH j hj (hpb ▸ hBr)
          rw [hr] at hr'; cases hr'
        | some r => exact ⟨r, rfl, hh j r hr⟩
  have hact : ∀ j < A.nA, A.pb j ∈ st.rev := fun j hj => hrev _ (hA.pb_unit j hj).1 (hA.pb_unit j hj).2
  refine ⟨hbs, hrev, ?_, ?_⟩
  · cases hl : st.held with
    | nil => rfl
    | cons r l =>
      have hm : r ∈ st.held := by rw [hl]; simp
      have ⟨hn, hr⟩ := I.base.hact r hm
      exact absurd (hact _ hn) hr
  · intro j hj
    obtain ⟨c, hc, _⟩ := I.base.coh j hj (hact j hj)
    simp [hc]

end SvelteAsync.Full
