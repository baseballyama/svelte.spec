/-
  Annex D.9 (SvelteAsync), work package 08-async-12: the theorems about the runtime half of async.suspending.positions,
  for every component, every reachable state and every position.

  * `position_evaluated`: in the real world and in the view of every open batch, every async expression in the content
    that the blocks select is evaluated, with the signal values of that world;
  * `position_shown`: every expression of a node that shows is settled, its evaluation used the committed values and the
    outcomes of its own calls, and the DOM has its value (or its reason) at its position;
  * `update_waits`, `step_written`, `dom_waits`: an update is kept until the async expressions of its view that would
    show have settled, whatever their position is, and until then the DOM does not change;
  * `position_await`: the operand of an await block, which is evaluated in the same way, but never waited for;
  * `calls_selected`: nothing is evaluated in a branch that is not selected;
  * `nothing_left`: when no promise is pending any more, everything is committed and shows.
-/
import SvelteAsync.Pkg08Async12Dom

namespace SvelteAsync.Pkg08Async12

open SvelteReactivity (Sig)
open SvelteAsync (W dedup)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ## Every position is evaluated -/

/-- `σ` and `rs` are the signal values and the runs of a world of `st`: the real world with the committed values, or the
  view of an open batch. (sec-async-batch-view) -/
def IsWorld (A : App V) (st : St V) (σ : Sig → V) (rs : List (Run V)) : Prop :=
  σ = world A st ∧ rs = st.recs ∨ ∃ b ∈ st.bs, σ = view A st b ∧ rs = b.runs

theorem world_coh {A : App V} {st : St V} (h : Rest A st) {σ : Sig → V} {rs : List (Run V)} (hw : IsWorld A st σ rs) :
    Coh A σ rs ∧ (∀ r ∈ rs, r ∈ held st) ∧ ∀ r ∈ rs, LedW A st.log r := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩
  · exact ⟨h.coh, fun r hr => mem_held.2 (.inl hr), h.ledW⟩
  · exact ⟨h.bcoh b hb, fun r hr => mem_held.2 (.inr ⟨b, hb, hr⟩), h.bledW b hb⟩

/-- The evaluation `r` of the async expression `p` in the surroundings `c` of a world: it evaluates `p` with the signal
  values `σ` of the world and the locals of the content; what it awaits is called; every outcome that it continued with is
  the outcome of the promise of its own operand. (async.expr.value, async.expr.context-restored) -/
def Evaluates (A : App V) (st : St V) (σ : Sig → V) (c : Ctx V) (us : List Nat) (p : Prg V) (r : Run V) : Prop :=
  r.res A = eval A.imm (env σ c.loc) us p r.ans ∧ Led A st.log r ∧ LedW A st.log r

/-- **Every async expression is evaluated, at every position** (async.suspending.positions): in every world, a node in the
  content that the blocks select (`Sel`) has a run for each of its async expressions `exprs t`, whatever its position is: a
  tag, an attribute, a directive, a prop, an argument, the expression of a block... None waits for another one of the
  same content (async.expr.concurrent), and the content depends on the values of these very runs. -/
theorem position_evaluated {A : App V} {st : St V} (h : Reach A st) {σ : Sig → V} {rs : List (Run V)}
    (hw : IsWorld A st σ rs) {t : T V} {c : Ctx V} (hs : Sel A σ (states A rs) A.tmpl .root t c) {n : Nat} {pos : Pos}
    {us : List Nat} {p : Prg V} (he : (exprs t)[n]? = some (pos, .asy us p)) :
    ∃ r ∈ rs, r.inst = c.inst n pos .expr us p ∧ Evaluates A st σ c us p r ∧
      entE σ (states A rs) c n pos (.asy us p) = (r.res A).st.ent := by
  have R := reach_rest h
  obtain ⟨hc, hh, hl⟩ := world_coh R hw
  have hi : c.inst n pos .expr us p ∈ insts A σ (states A rs) := mem_walk_sel.2 ⟨t, c, hs, heads_of he⟩
  obtain ⟨r, hr, h1, -, h3⟩ := coh_run hc hi rfl
  refine ⟨r, hr, h1, ⟨?_, (R.good r (List.mem_append_left _ (hh r hr))).2.1, hl r hr⟩, by simp only [entE, h3]⟩
  simp only [Run.res, h1, hc.2 r hr]; rfl

/-- The runs of a world are those of the async expressions in the content that its blocks select, and of the operands of
  the await blocks there: no other expression is evaluated. (async.expr.untaken-branch) -/
theorem run_selected {A : App V} {st : St V} (h : Reach A st) {σ : Sig → V} {rs : List (Run V)}
    (hw : IsWorld A st σ rs) {r : Run V} (hr : r ∈ rs) :
    ∃ t c, Sel A σ (states A rs) A.tmpl .root t c ∧ r.inst ∈ heads c t :=
  mem_walk_sel.1 (coh_mem (world_coh (reach_rest h) hw).1 hr).1

/-- **Nothing is called in a branch that is not selected** (async.expr.untaken-branch): the expression of every call in the
  log was in the content that the blocks selected, for some signal values and the outcomes of evaluations. -/
theorem calls_selected {A : App V} {st : St V} (h : Reach A st) {r : Run V} {v : V} (hr : .call r v ∈ st.log) :
    ∃ σ rs t c, Coh A σ rs ∧ Sel A σ (states A rs) A.tmpl .root t c ∧ r.inst ∈ heads c t := by
  obtain ⟨σ, rs, h1, s, h2, -, h3⟩ := (reach_rest h).calls r v hr
  obtain ⟨t, c, h4, h5⟩ := mem_walk_sel.1 (coh_mem h1 h2).1
  exact ⟨σ, rs, t, c, h1, h4, h3 ▸ h5⟩

/-! ## Every position shows its value -/

/-- What the expression `e` at the `n`-th place of a node with the surroundings `c` gave in the real world: a synchronous
  one is evaluated with the committed values; an async one has a run, which has settled. (async.expr.value) -/
def Gives (A : App V) (st : St V) (c : Ctx V) (n : Nat) (pos : Pos) : Ex V → Out V → Prop
  | .sync p, o => evalS (env (world A st) c.loc) p = some o
  | .asy us p, o => ∃ r ∈ st.recs, r.inst = c.inst n pos .expr us p ∧ Evaluates A st (world A st) c us p r ∧
      (eval A.imm (env (world A st) c.loc) us p r.ans).st = .done o

/-- The part of the DOM of the component that shows. (sec-createboundarycontent) -/
abbrev Seen (A : App V) (st : St V) (t : T V) (c : Ctx V) : Prop :=
  Shown A (world A st) (states A st.recs) st.rev (altOf A st) A.tmpl .root t c

theorem rest_done {A : App V} {st : St V} (h : Rest A st) :
    ∀ i ∈ insts A (world A st) (states A st.recs), i.kind = .expr → i.vis st.rev = true →
      (states A st.recs i).isDone = true := by
  intro i hi hk hv
  obtain ⟨r, hr, rfl, -, h3⟩ := coh_run h.coh hi (by simp [Inst.isAsync, hk])
  rw [h3]
  have := h.vis r hr
  simpa [blocks, hk, hv] using this

/-- **Every position shows its value** (async.suspending.positions, async.expr.value): let `t` be a node of the content that
  shows, and `e` its `n`-th expression, at the position `pos`. Then `e` has settled with an outcome `o` that it gave for the
  committed values, and the DOM has `o` at this position: the value (`use`), or the reason of the rejection (`thrown`). -/
theorem position_shown {A : App V} {st : St V} (h : Reach A st) {d : List (DTok V)} (hd : dom A st = some d) {t : T V}
    {c : Ctx V} (hs : Seen A st t c) {n : Nat} {pos : Pos} {e : Ex V} (he : (exprs t)[n]? = some (pos, e)) :
    ∃ o, Gives A st c n pos e o ∧ entE (world A st) (states A st.recs) c n pos e = some o ∧
      tokOf pos (.at n :: c.path) (some o) ∈ d := by
  have R := reach_rest h
  unfold dom at hd
  split at hd
  · rename_i hr
    cases hd
    have hu : ∀ u ∈ (Ctx.root : Ctx V).units, u ∈ st.rev := by
      intro u hu; rw [List.mem_singleton.1 hu]; exact hr
    have key : ∃ o, Gives A st c n pos e o ∧ entE (world A st) (states A st.recs) c n pos e = some o := by
      cases e with
      | sync p =>
        have hf := shown_full hs hu (fun e he => by cases he) (rest_done R)
        have := evalS_some (env_some (σ := world A st) hf) p
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 this
        exact ⟨o, ho, ho⟩
      | asy us p =>
        obtain ⟨r, hr, h1, h2, h3⟩ := position_evaluated h (.inl ⟨rfl, rfl⟩) hs.sel he
        have hv : (c.inst n pos .expr us p).vis st.rev = true := vis_iff.2 (hs.vis hu)
        have := R.vis r hr
        simp only [blocks, h1, hv, Ctx.inst, beq_self_eq_true, Bool.and_true, Bool.true_and, Bool.not_eq_false'] at this
        cases hst : (r.res A).st with
        | done o => exact ⟨o, ⟨r, hr, h1, h2, by rw [← h2.1]; exact hst⟩, by rw [h3, hst]; rfl⟩
        | wait v => simp only [Ctx.inst] at hv; simp [hst, hv, PSt.isDone, PSt.ent] at this
        | stuck => simp only [Ctx.inst] at hv; simp [hst, hv, PSt.isDone, PSt.ent] at this
    obtain ⟨o, h1, h2⟩ := key
    refine ⟨o, h1, h2, mem_render.2 ⟨t, c, hs, ?_⟩⟩
    refine List.mem_append_left _ (List.mem_append_left _ (tokL_mem.2 ⟨n, pos, e, he, ?_⟩))
    rw [Nat.zero_add, h2]
  · cases hd

/-- **The DOM never shows an expression that has not settled** (async.expr.value, async.initial.root-waits), at no
  position. -/
theorem no_hole {A : App V} {st : St V} (h : Reach A st) {d : List (DTok V)} (hd : dom A st = some d) (pos : Pos)
    (p : Path V) : DTok.hole pos p ∉ d := by
  intro hp
  have hd' := hd
  unfold dom at hd'
  split at hd'
  · cases hd'
    obtain ⟨t, c, hs, hx⟩ := mem_render.1 hp
    simp only [own, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨m, q, e, h1, h2⟩ := tokL_mem.1 hx
      obtain ⟨o, -, h3, -⟩ := position_shown h hd hs h1
      rw [Nat.zero_add, h3] at h2
      cases o <;> cases h2
    · cases t <;> simp [cover] at hx
    · cases t <;> simp at hx
  · cases hd'

/-! ## Updates wait for every position -/

/-- In a coherent table, if no async expression that shows awaits an operand, all that show have settled.
  (sec-settlerun, step 5) -/
theorem coh_done {A : App V} {σ : Sig → V} {rs : List (Run V)} (h : Coh A σ rs) {rev : List (Path V)}
    (hw : ∀ r ∈ rs, r.inst.kind = .expr → r.inst.vis rev = true → ∀ v, (r.res A).st ≠ .wait v) :
    ∀ i ∈ insts A σ (states A rs), i.isAsync = true → i.vis rev = true →
      Full i.loc ∧ (i.kind = .expr → (states A rs i).isDone = true) := by
  classical
  let ch : Inst V → PSt V := fun i =>
    if i ∈ insts A σ (states A rs) ∧ i.isAsync = true then states A rs i else .done (.ok default)
  have hch : ∀ i ∈ insts A σ (states A rs), i.isAsync = true → ch i = states A rs i := fun i hi ha => by
    simp only [ch]; rw [ite_eq_left ⟨hi, ha⟩]
  have hwalk : walk A σ ch A.tmpl .root = insts A σ (states A rs) := walk_congr _ _ hch
  have ns : ∀ i : Inst V, Full i.loc → ch i ≠ .stuck := by
    intro i hf
    simp only [ch]
    split
    · rename_i hi
      obtain ⟨r, hr, h1, -, h3⟩ := coh_run h hi.1 hi.2
      rw [h3]
      simp only [Run.res, h1, h.2 r hr]
      exact eval_not_stuck (env_some hf) _ _ _
    · simp
  intro i hi ha hv
  have := walk_done (A := A) (σ := σ) (rev := rev) ns A.tmpl .root (fun e he => by cases he) (by
    intro j hj hk hjv v
    rw [hwalk] at hj
    have ja : j.isAsync = true := by simp [Inst.isAsync, hk]
    rw [hch j hj ja]
    obtain ⟨r, hr, rfl, -, h3⟩ := coh_run h hj ja
    rw [h3]; exact hw r hr hk hjv v) i (hwalk ▸ hi) ha hv
  rw [hch i hi ha] at this
  exact this

/-- If something blocks, an async expression in content that shows awaits an operand. (sec-settlerun, step 5) -/
theorem coh_blocks {A : App V} {σ : Sig → V} {rs : List (Run V)} (h : Coh A σ rs) {rev : List (Path V)} {r : Run V}
    (hr : r ∈ rs) (hb : blocks A rev r = true) :
    ∃ s ∈ rs, s.inst.kind = .expr ∧ s.inst.vis rev = true ∧ ∃ v, (s.res A).st = .wait v := by
  apply Classical.byContradiction
  intro hn
  simp only [blocks, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  obtain ⟨h4, h5⟩ := coh_mem h hr
  have hf := (coh_done h (fun s hs k v w e => hn ⟨s, hs, k, v, w, e⟩) r.inst h4 h5 h2).1
  cases hst : (r.res A).st with
  | done o => rw [hst] at h3; cases h3
  | wait v => exact hn ⟨r, hr, h1, h2, v, hst⟩
  | stuck =>
    simp only [Run.res, h.2 r hr] at hst
    exact eval_not_stuck (env_some hf) _ _ _ hst

/-- A run of an async expression that awaits an operand awaits one whose promise has not settled.
  (sec-settlerun, step 4) -/
theorem wait_pending {A : App V} {st : St V} (h : Rest A st) {r : Run V} (hr : r ∈ held st) (hk : r.inst.kind = .expr)
    {v : V} (hv : (r.res A).st = .wait v) : r.cid ∉ st.gone := by
  intro hg
  have := h.lateO r hr (by simp [late, waits, hv, hg])
  simp [isOp, hk] at this

/-- **An update waits for the async expressions of its view, at every position** (async.batch.wait,
  sec-commitbatch step 4): an open batch waits for the promise of an async expression that would show, which has been called
  in its view and has not settled. The expression is one of the `exprs` of a node in the content that the blocks select for
  the values of the view, so it can have any position but that of the operand of an await block, for which nothing waits
  (async.expr.await-block). -/
theorem update_waits {A : App V} {st : St V} (h : Reach A st) {b : Batch V} (hb : b ∈ st.bs) :
    ∃ t c n pos us p, Sel A (view A st b) (states A b.runs) A.tmpl .root t c ∧
      (exprs t)[n]? = some (pos, .asy us p) ∧ (∀ u ∈ c.units, u ∈ st.rev) ∧
      ∃ r ∈ b.runs, r.inst = c.inst n pos .expr us p ∧ Evaluates A st (view A st b) c us p r ∧ r.cid ∉ st.gone ∧
        ∃ v, (r.res A).st = .wait v ∧ ∃ r0, .call r0 v ∈ st.log ∧ r0.cid = r.cid := by
  have R := reach_rest h
  have hc := R.bcoh b hb
  have hw := R.waits b hb
  simp only [ready, List.all_eq_false, Bool.not_eq_true', Bool.not_eq_false] at hw
  obtain ⟨r0, h0, hbl⟩ := hw
  obtain ⟨r, hr, hk, hv, v, hst⟩ := coh_blocks hc h0 hbl
  have hh : r ∈ held st := mem_held.2 (.inr ⟨b, hb, hr⟩)
  obtain ⟨t, c, hs, hi⟩ := mem_walk_sel.1 (coh_mem hc hr).1
  obtain ⟨n, pos, us, p, he, hri⟩ := exprs_of hi hk
  refine ⟨t, c, n, pos, us, p, hs, he, ?_, r, hr, hri, ⟨?_, (R.good r (List.mem_append_left _ hh)).2.1, R.bledW b hb r hr⟩,
    wait_pending R hh hk hst, v, hst, R.bledW b hb r hr v hst⟩
  · have := vis_iff.1 hv
    rwa [(heads_ctx hi).2.1] at this
  · simp only [Run.res, hri, hc.2 r hr]; rfl

/-- The writes of the updates so far: those that are committed, and those of the open batches. (sec-async-commit) -/
def written (st : St V) : List (W V) := st.done ++ (st.bs.map (·.ws)).flatten

omit [Inhabited V] [DecidableEq V] in
theorem mem_written {st : St V} {w : W V} : w ∈ written st ↔ w ∈ st.done ∨ ∃ b ∈ st.bs, w ∈ b.ws := by
  simp only [written, List.mem_append, List.mem_flatten, List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨b, hb, rfl⟩, h⟩)
    · exact .inl h
    · exact .inr ⟨b, hb, h⟩
  · rintro (h | ⟨b, hb, h⟩)
    · exact .inl h
    · exact .inr ⟨_, ⟨b, hb, rfl⟩, h⟩

theorem written_validate (A : App V) (st : St V) : written (validate A st) = written st := by
  have hsig := valL_sigs A st st.bs st.nseq []
  simp only [List.nil_append] at hsig
  have := congrArg (List.map (fun x : Nat × List Nat × List (W V) => x.2.2)) hsig
  rw [List.map_map, List.map_map] at this
  show st.done ++ ((valL A st st.nseq [] st.bs).map (·.ws)).flatten = _
  rw [show (valL A st st.nseq [] st.bs).map (·.ws) = st.bs.map (·.ws) from this]; rfl

theorem written_advance {A : App V} {st st' : St V} (h : Mid A st) (ha : advance A st = some st') :
    ∀ w ∈ written st, w ∈ written st' := by
  unfold advance at ha
  split at ha
  · rename_i c hc
    have h1 := List.mem_of_find?_eq_some hc
    split at ha
    · rename_i a hn
      cases ha
      rw [written_validate]
      intro w hw
      obtain ⟨ha1, ha2⟩ := nearest_mem hn
      have hne : a.id ≠ c.id := by
        simp only [incl, Batch.key, Bool.and_eq_true, decide_eq_true_eq] at ha2; exact Nat.ne_of_lt (of_decide_eq_true ha2.1)
      have hm : ({ a with ids := a.ids ++ c.ids, ws := c.ws ++ a.ws, runs := c.runs ++ a.runs } : Batch V) ∈
          (mergeB st a c).bs :=
        List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha1, by simpa using hne⟩, by simp⟩
      rcases mem_written.1 hw with hw | ⟨b, hb, hw⟩
      · exact mem_written.2 (.inl hw)
      · by_cases e1 : b.id = c.id
        · rw [id_inj h.ids hb h1 e1] at hw
          exact mem_written.2 (.inr ⟨_, hm, List.mem_append_left _ hw⟩)
        · by_cases e2 : b.id = a.id
          · rw [id_inj h.ids hb ha1 e2] at hw
            exact mem_written.2 (.inr ⟨_, hm, List.mem_append_right _ hw⟩)
          · exact mem_written.2 (.inr ⟨b, List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simpa using e1⟩, by simp [e2]⟩, hw⟩)
    · cases ha
      rw [written_validate]
      intro w hw
      rcases mem_written.1 hw with hw | ⟨b, hb, hw⟩
      · exact mem_written.2 (.inl (List.mem_append_right _ hw))
      · by_cases e1 : b.id = c.id
        · rw [id_inj h.ids hb h1 e1] at hw
          exact mem_written.2 (.inl (List.mem_append_left _ hw))
        · exact mem_written.2 (.inr ⟨b, List.mem_filter.2 ⟨hb, by simpa using e1⟩, hw⟩)
  · cases ha

theorem written_stab {A : App V} : ∀ (n : Nat) (st : St V), Mid A st → ∀ w ∈ written st, w ∈ written (stab A n st)
  | 0, _, _, _, h => h
  | n + 1, st, hm, w, h => by
    rw [stab]
    split
    · exact h
    · rename_i st' ha
      exact written_stab n st' (advance_mid hm ha).1 w (written_advance hm ha w h)

/-- **No write is lost** (sec-async-commit): a write of an update is committed, or it is in an open batch, which
  waits (`update_waits`); and this stays so. -/
theorem step_written {A : App V} {st : St V} (h : Reach A st) (e : Event V) :
    ∀ w ∈ written st, w ∈ written (step A st e) := by
  have R := reach_rest h
  intro w hw
  cases e with
  | update t ws =>
    simp only [step]
    split
    · refine written_stab _ _ (validate_mid (addBatch_pre R.toMid ‹_› ws)) w ?_
      rw [written_validate]
      rcases mem_written.1 hw with hw | ⟨b, hb, hw⟩
      · exact mem_written.2 (.inl hw)
      · exact mem_written.2 (.inr ⟨b, List.mem_append_left _ hb, hw⟩)
    · exact hw
  | settle x o =>
    simp only [step]
    split
    · rename_i hp
      refine written_stab _ _ (validate_mid (reveal_pre (record_pre R hp o))) w ?_
      rw [written_validate]
      show w ∈ written (record A st x o)
      rcases mem_written.1 hw with hw | ⟨b, hb, hw⟩
      · exact mem_written.2 (.inl (by rw [(record_fields A st x o).2.2.1]; exact hw))
      · refine mem_written.2 (.inr ?_)
        unfold record; simp only; split
        · exact ⟨b, List.mem_append_left _ hb, hw⟩
        · exact ⟨_, List.mem_map_of_mem hb, hw⟩
    · exact hw

/-- The writes of an update are among the writes. (sec-ensurebatch) -/
theorem update_written {A : App V} {st : St V} (h : Reach A st) {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V)) :
    ∀ p ∈ dedup ws, (⟨p.1, p.2, t⟩ : W V) ∈ written (step A st (.update t ws)) := by
  intro p hp
  simp only [step, ht, ↓reduceIte]
  refine written_stab _ _ (validate_mid (addBatch_pre (reach_rest h).toMid ht ws)) _ ?_
  rw [written_validate]
  exact mem_written.2 (.inr ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), List.mem_map_of_mem hp⟩)

/-! ## The DOM does not change while something waits -/

/-- The committed content that shows: the DOM without the states of the promises of await blocks in open batches.
  (sec-createboundarycontent) -/
def content (A : App V) (st : St V) : Option (List (DTok V)) :=
  if [] ∈ st.rev then some (render A (world A st) (states A st.recs) st.rev (fun _ => none) A.tmpl Ctx.root) else none

/-- A commit of a batch, or a boundary that shows its content. (sec-async-commit, sec-createboundarycontent) -/
def Ev.changes : Ev V → Bool
  | .commit _ | .reveal _ => true
  | _ => false

/-- From `st` to `st'` the log grew, and the content that shows is the same unless there was a commit or a boundary has
  shown its content. (async.batch.wait) -/
def Keeps (A : App V) (st st' : St V) : Prop :=
  ∃ ext, st'.log = st.log ++ ext ∧ ((∃ ev ∈ ext, ev.changes = true) ∨ content A st' = content A st)

theorem Keeps.trans {A : App V} {a b c : St V} (h : Keeps A a b) (h' : Keeps A b c) : Keeps A a c := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨m, h3, h4⟩ := h'
  refine ⟨l ++ m, by rw [h3, h1, List.append_assoc], ?_⟩
  rcases h2 with ⟨e, he, h⟩ | h2
  · exact .inl ⟨e, List.mem_append_left _ he, h⟩
  · rcases h4 with ⟨e, he, h⟩ | h4
    · exact .inl ⟨e, List.mem_append_right _ he, h⟩
    · exact .inr (h4.trans h2)

theorem keeps_calls {A : App V} {st st' : St V} {rs : List (Run V)} (hl : st'.log = logCalls A rs st.log)
    (h1 : st'.done = st.done) (h2 : st'.recs = st.recs) (h3 : st'.rev = st.rev) : Keeps A st st' := by
  obtain ⟨⟨ext, h, -⟩, -⟩ := logCalls_spec A rs st.log
  refine ⟨ext, hl.trans h, .inr ?_⟩
  simp only [content, world, h1, h2, h3]

theorem keeps_validate (A : App V) (st : St V) : Keeps A st (validate A st) := keeps_calls rfl rfl rfl rfl

theorem revealL_append (A : App V) (recs : List (Run V)) : ∀ (us : List (Inst V)) (rev : List (Path V)),
    ∃ l, revealL A recs us rev = rev ++ l
  | [], rev => ⟨[], by simp [revealL]⟩
  | u :: us, rev => by
    rw [revealL]
    obtain ⟨l, h⟩ := revealL_append A recs us (if shows A recs rev u then rev ++ [u.path] else rev)
    rw [h]
    split
    · exact ⟨u.path :: l, by simp⟩
    · exact ⟨l, rfl⟩

theorem keeps_reveal (A : App V) (st : St V) : Keeps A st (reveal A st) := by
  obtain ⟨l, hl⟩ := revealL_append A st.recs (rootUnit :: units A (world A st) st.recs) st.rev
  refine ⟨_, rfl, ?_⟩
  cases l with
  | nil =>
    right
    have : (reveal A st).rev = st.rev := by simp only [reveal]; rw [hl]; simp
    simp only [content, world, this]; rfl
  | cons u l =>
    left
    refine ⟨.reveal u, ?_, rfl⟩
    rw [hl]; simp

theorem keeps_advance {A : App V} {st st' : St V} (ha : advance A st = some st') : Keeps A st st' := by
  unfold advance at ha
  split at ha
  · split at ha
    · cases ha
      exact Keeps.trans ⟨[], by simp [mergeB], .inr rfl⟩ (keeps_validate A _)
    · cases ha
      refine Keeps.trans ?_ (keeps_validate A _)
      exact Keeps.trans ⟨_, rfl, .inl ⟨_, List.mem_singleton.2 rfl, rfl⟩⟩ (keeps_reveal A _)
  · cases ha

theorem keeps_stab {A : App V} : ∀ (n : Nat) (st : St V), Keeps A st (stab A n st)
  | 0, st => ⟨[], by simp [stab], .inr rfl⟩
  | n + 1, st => by
    rw [stab]
    split
    · exact ⟨[], by simp, .inr rfl⟩
    · rename_i st' ha; exact (keeps_advance ha).trans (keeps_stab n st')

theorem keeps_settle (A : App V) (st : St V) : Keeps A st (settle A st) :=
  (keeps_stab _ st).trans (keeps_calls rfl rfl rfl rfl)

/-- The outcome of a promise changes nothing that shows: what shows has settled, and the operand of an await block goes
  on in a new batch. (sec-settlerun, sec-async-await-block) -/
theorem keeps_record {A : App V} {st : St V} (h : Rest A st) (x : RId V × Nat) (o : Out V) :
    Keeps A st (valW A (record A st x o)) := by
  obtain ⟨e1, e2, e3, e4, -, -⟩ := record_fields A st x o
  obtain ⟨⟨ext, hl, -⟩, -⟩ := logCalls_spec A (valW A (record A st x o)).recs (record A st x o).log
  refine ⟨.settle x o :: ext, by rw [show (valW A (record A st x o)).log = _ from hl, e1]; simp, .inr ?_⟩
  have hrev : (valW A (record A st x o)).rev = st.rev := e4
  have hw : world A (valW A (record A st x o)) = world A st := by simp only [world]; rw [show (valW A (record A st x o)).done = _ from e3]
  simp only [content, hrev, hw]
  split
  · rename_i hr
    have hsh := valW_shown (st1 := record A st x o) h.coh e3
      (fun r hr hv ha p hl => record_shown h.vis x o hr hv ha p hl)
    obtain ⟨-, c2, c3⟩ := coh_table (A := A) (σ := world A (record A st x o))
      (f := pick A (world A (record A st x o)) (fun _ => true) (fun _ => true) (record A st x o).recs []
        (record A st x o).nseq 0) (fun i => pick_inst ..)
    have hw' : world A (record A st x o) = world A st := by simp only [world, e3]
    congr 1
    refine render_agree A.tmpl .root (fun u hu => by rw [List.mem_singleton.1 hu]; exact hr) (fun i hi ha hv => ?_)
    refine (?_ : states A (table A _ _) i = _).trans (hsh i hi ha hv)
    have hin : i ∈ insts A (world A (record A st x o)) (states A (valW A (record A st x o)).recs) := by
      show i ∈ insts A _ (states A (table A _ _))
      rw [c2, hw']
      have hag := walk_agree (A := A) (rev := st.rev) A.tmpl .root hsh
      refine walk_agree (rev := st.rev) (ch' := states A st.recs) A.tmpl .root (fun j hj hja hjv => ?_) i hi hv
      have := hag j (by simp only [hw']; exact hj) hjv
      have := hsh j this hja hjv
      rw [hw'] at this
      exact this.symm
    simp only [states]
    rw [c3 i hin ha]
  · rfl

/-- **The DOM changes only with a commit** (async.batch.wait, async.initial.root-waits): if an input commits no batch
  and lets no boundary show its content, the committed content that shows is what it was; so an async expression at any
  position that has been started again shows its new value only when the update has finished. -/
theorem dom_waits {A : App V} {st : St V} (h : Reach A st) (e : Event V) :
    ∃ ext, (step A st e).log = st.log ++ ext ∧
      ((∃ ev ∈ ext, ev.changes = true) ∨ content A (step A st e) = content A st) := by
  have R := reach_rest h
  have refl : Keeps A st st := ⟨[], by simp, .inr rfl⟩
  cases e with
  | update t ws =>
    simp only [step]
    split
    · refine Keeps.trans ?_ (keeps_settle A _)
      exact Keeps.trans ⟨[], by simp [addBatch], .inr rfl⟩ (keeps_validate A _)
    · exact refl
  | settle x o =>
    simp only [step]
    split
    · refine Keeps.trans ?_ (keeps_settle A _)
      exact ((keeps_record R x o).trans (keeps_reveal A _)).trans (keeps_validate A _)
    · exact refl

/-- **The outcome of a promise that no world waits for changes nothing** (sec-settlerun, step 2): that of an evaluation
  whose expression was started again, or whose content has been destroyed. -/
theorem obsolete_ignored {A : App V} {st : St V} {x : RId V × Nat} (o : Out V)
    (h : ∀ r ∈ held st ++ st.aw, waits A x r = false) : step A st (.settle x o) = st := by
  have : pendingC A st x = false := by
    simp only [pendingC, Bool.and_eq_false_iff, List.any_eq_false]
    exact .inr (fun r hr => by simp [h r hr])
  simp [step, this]

/-! ## Await blocks -/

omit [Inhabited V] in
theorem latestAt_spec (p : Path V) : ∀ rs : List (Run V),
    match latestAt p rs with
    | some l => l ∈ rs ∧ l.rid.path = p ∧ ∀ r ∈ rs, r.rid.path = p → r.rid.seq ≤ l.rid.seq
    | none => ∀ r ∈ rs, r.rid.path ≠ p
  | [] => by simp [latestAt]
  | r :: rs => by
    have ih := latestAt_spec p rs
    simp only [latestAt]
    cases hl : latestAt p rs with
    | none =>
      rw [hl] at ih
      simp only at ih ⊢
      by_cases hp : r.rid.path = p
      · simp only [hp, ↓reduceIte]
        refine ⟨List.mem_cons_self, trivial, fun s hs hsp => ?_⟩
        rcases List.mem_cons.1 hs with rfl | hs
        · exact Nat.le_refl _
        · exact absurd hsp (ih s hs)
      · simp only [hp, ↓reduceIte]
        intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact hp
        · exact ih s hs
    | some l =>
      rw [hl] at ih
      simp only at ih ⊢
      obtain ⟨h1, h2, h3⟩ := ih
      by_cases hp : r.rid.path = p ∧ l.rid.seq < r.rid.seq
      · simp only [hp, and_self, ↓reduceIte]
        refine ⟨List.mem_cons_self, trivial, fun s hs hsp => ?_⟩
        rcases List.mem_cons.1 hs with rfl | hs
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (h3 s hs hsp) hp.2)
      · rw [ite_eq_right hp]
        refine ⟨List.mem_cons_of_mem _ h1, h2, fun s hs hsp => ?_⟩
        rcases List.mem_cons.1 hs with rfl | hs
        · exact Nat.le_of_not_lt (fun hlt => hp ⟨hsp, hlt⟩)
        · exact h3 s hs hsp

/-- **The operand of an await block has special semantics** (async.expr.await-block, async.expr.await-block-latest). At an
  await block that shows, the operand has a run `r` in the real world, which evaluates it with the committed values like
  every other async expression; the block does not wait for it, but shows the branch for the state of its promise
  (`promise`: pending, fulfilled or rejected). While an open batch has evaluated the operand again, the block shows the
  state of the latest evaluation `l` instead (`other`). -/
theorem position_await {A : App V} {st : St V} (h : Reach A st) {d : List (DTok V)} (hd : dom A st = some d)
    {us : List Nat} {p : Prg V} {t0 t1 t2 : T V} {c : Ctx V} (hs : Seen A st (.awb us p t0 t1 t2) c) :
    ∃ r ∈ st.recs, r.inst = c.inst 0 .await .op us p ∧ Evaluates A st (world A st) c us p r ∧
      (.promise (.at 0 :: c.path) (r.res A).st ∈ d ∨
        ∃ l ∈ st.aw, l.rid.path = .at 0 :: c.path ∧ l.rid ≠ r.rid ∧ st.bs ≠ [] ∧
          (∀ s ∈ held st, isOp s = true → s.rid.path = l.rid.path → s.rid.seq ≤ l.rid.seq) ∧
          Led A st.log l ∧ LedW A st.log l ∧ .other (.at 0 :: c.path) (l.res A).st ∈ d) := by
  have R := reach_rest h
  unfold dom at hd
  split at hd
  · cases hd
    have hi : c.inst 0 .await .op us p ∈ insts A (world A st) (states A st.recs) :=
      mem_walk_sel.2 ⟨_, c, hs.sel, List.mem_singleton.2 rfl⟩
    obtain ⟨r, hr, h1, h2, h3⟩ := coh_run R.coh hi rfl
    refine ⟨r, hr, h1, ⟨?_, (R.good r (List.mem_append_left _ (mem_held.2 (.inl hr)))).2.1, R.ledW r hr⟩, ?_⟩
    · simp only [Run.res, h1, R.coh.2 r hr]; rfl
    · cases ha : altOf A st (.at 0 :: c.path) with
      | none =>
        refine .inl (mem_render.2 ⟨_, c, hs, ?_⟩)
        simp only [own, ha, h3]; simp
      | some s =>
        have hbs : st.bs ≠ [] := by
          intro hb; simp [altOf, hb] at ha
        have ha' := ha
        have hpath : (c.inst 0 .await .op us p).path = .at 0 :: c.path := rfl
        rw [hpath] at h2
        have hbs' : st.bs.isEmpty = false := by simpa using hbs
        have sp := latestAt_spec (.at 0 :: c.path) st.aw
        simp only [altOf, hbs', Bool.false_eq_true, ↓reduceIte, h2] at ha'
        cases hla : latestAt (.at 0 :: c.path) st.aw with
        | none => rw [hla] at ha'; cases ha'
        | some l =>
          rw [hla] at ha' sp
          simp only at ha' sp
          split at ha'
          · cases ha'
          · rename_i hne
            cases ha'
            refine .inr ⟨l, sp.1, sp.2.1, hne, hbs, ?_, (R.good l (List.mem_append_right _ sp.1)).2.1, R.awW l sp.1,
              mem_render.2 ⟨_, c, hs, ?_⟩⟩
            · intro s hs' ho hsp
              obtain ⟨l', h4, h5, h6⟩ := R.top s hs' ho
              exact Nat.le_trans h6 (sp.2.2 l' h4 (by rw [h5, hsp, sp.2.1]))
            · simp only [own, cover, ha]; simp
  · cases hd

/-- When no batch is open, an await block shows the state in which the promise of its operand is: if the evaluation
  awaits something, that has not settled. (async.expr.await-block) -/
theorem await_current {A : App V} {st : St V} (h : Reach A st) (hb : st.bs = []) {r : Run V} (hr : r ∈ st.recs) {v : V}
    (hv : (r.res A).st = .wait v) : r.cid ∉ st.gone := by
  intro hg
  obtain ⟨b, hb', -⟩ := (reach_rest h).lateW r hr (by simp [late, waits, hv, hg])
  rw [hb] at hb'; cases hb'

/-! ## The end -/

/-- The root boundary shows its content, or an async expression in it holds it up. (async.initial.root-waits) -/
def RootOk (A : App V) (st : St V) : Prop :=
  [] ∈ st.rev ∨ st.rev = [] ∧ ∃ r ∈ st.recs, blocks A [[]] r = true

theorem revealL_mono (A : App V) (recs : List (Run V)) (us : List (Inst V)) {rev : List (Path V)} {u : Path V}
    (h : u ∈ rev) : u ∈ revealL A recs us rev := by
  obtain ⟨l, e⟩ := revealL_append A recs us rev
  rw [e]; exact List.mem_append_left _ h

theorem revealL_none (A : App V) (recs : List (Run V)) : ∀ us : List (Inst V), (∀ u ∈ us, u.units ≠ []) →
    revealL A recs us [] = []
  | [], _ => rfl
  | u :: us, h => by
    have : shows A recs [] u = false := by
      have := h u List.mem_cons_self
      cases hu : u.units with
      | nil => exact absurd hu this
      | cons a l => simp [shows, Inst.vis, hu]
    rw [revealL, this]
    exact revealL_none A recs us (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem reveal_root {A : App V} {st : St V} (h : [] ∈ st.rev ∨ st.rev = []) : RootOk A (reveal A st) := by
  rcases h with h | h
  · exact .inl (revealL_mono _ _ _ h)
  · simp only [RootOk, reveal, h, revealL]
    cases hs : shows A st.recs [] rootUnit with
    | true => exact .inl (revealL_mono _ _ _ (by simp [rootUnit]))
    | false =>
      refine .inr ⟨revealL_none A _ _ (fun u hu => ?_), ?_⟩
      · obtain ⟨-, l, hl⟩ := walk_ctx _ _ _ (List.mem_filter.1 hu).1
        rw [hl]; simp [Ctx.root]
      · simpa [shows, rootUnit, Inst.vis] using hs

theorem RootOk.rev {A : App V} {st : St V} (h : RootOk A st) : [] ∈ st.rev ∨ st.rev = [] := h.imp id (·.1)

theorem commit_root {A : App V} {st : St V} (h : RootOk A st) (c : Batch V) :
    [] ∈ (commitB A st c).rev ∨ (commitB A st c).rev = [] := by
  rcases h.rev with h | h
  · exact .inl (List.mem_filter.2 ⟨h, by simp⟩)
  · right; simp [commitB, h]

theorem advance_root {A : App V} {st st' : St V} (h : RootOk A st) (ha : advance A st = some st') : RootOk A st' := by
  unfold advance at ha
  split at ha
  · split at ha <;> cases ha
    · exact h
    · exact reveal_root (commit_root h _)
  · cases ha

theorem stab_root {A : App V} : ∀ (n : Nat) (st : St V), RootOk A st → RootOk A (stab A n st)
  | 0, _, h => h
  | n + 1, st, h => by
    rw [stab]
    split
    · exact h
    · rename_i st' ha; exact stab_root n st' (advance_root h ha)

theorem reach_root {A : App V} {st : St V} (h : Reach A st) : RootOk A st := by
  induction h with
  | init => exact reveal_root (.inr rfl)
  | @step st e _ ih =>
    cases e with
    | update t ws =>
      simp only [step]
      split
      · exact stab_root _ _ ih
      · exact ih
    | settle x o =>
      simp only [step]
      split
      · refine stab_root _ _ (reveal_root (A := A) (st := valW A (record A st x o)) ?_)
        have : (valW A (record A st x o)).rev = st.rev := (record_fields A st x o).2.2.2.1
        rw [this]; exact ih.rev
      · exact ih

/-- **Nothing waits for ever** (sec-settlerun, step 5): when every promise that a run awaits has settled, no batch is open,
  so that every write is committed, the component shows, and every await block shows the branch for the outcome of its
  operand. With `position_shown`, every expression then shows its value for the current values of the state. -/
theorem nothing_left {A : App V} {st : St V} (h : Reach A st) (hp : ∀ x, pendingC A st x = false) :
    st.bs = [] ∧ [] ∈ st.rev ∧ (∃ d, dom A st = some d) ∧ (∀ w ∈ written st, w ∈ st.done) ∧
      ∀ r ∈ st.recs, ∀ v, (r.res A).st ≠ .wait v := by
  have R := reach_rest h
  have hg : ∀ r ∈ held st, ∀ v, (r.res A).st = .wait v → r.cid ∈ st.gone := by
    intro r hr v hv
    have := hp r.cid
    simp only [pendingC, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, List.any_eq_false] at this
    rcases this with this | this
    · exact this
    · exact absurd (by simp [waits, hv]) (this r (List.mem_append_left _ hr))
  have hbs : st.bs = [] := by
    cases hb : st.bs with
    | nil => rfl
    | cons b bs =>
      obtain ⟨_, _, _, _, _, _, -, -, -, r, hr, -, -, h1, v, hv, -⟩ := update_waits h (hb ▸ List.mem_cons_self : b ∈ st.bs)
      exact absurd (hg r (mem_held.2 (.inr ⟨b, hb ▸ List.mem_cons_self, hr⟩)) v hv) h1
  have hrev : [] ∈ st.rev := by
    rcases reach_root h with h1 | ⟨-, r, hr, hb⟩
    · exact h1
    · obtain ⟨s, hs, hk, -, v, hv⟩ := coh_blocks R.coh hr hb
      have hm : s ∈ held st := mem_held.2 (.inl hs)
      exact absurd (hg s hm v hv) (wait_pending R hm hk hv)
  refine ⟨hbs, hrev, ⟨_, by simp only [dom, hrev, ↓reduceIte]; rfl⟩, ?_, ?_⟩
  · intro w hw
    rcases mem_written.1 hw with hw | ⟨b, hb, -⟩
    · exact hw
    · rw [hbs] at hb; cases hb
  · intro r hr v hv
    exact await_current h hbs hr hv (hg r (mem_held.2 (.inl hr)) v hv)

end SvelteAsync.Pkg08Async12
