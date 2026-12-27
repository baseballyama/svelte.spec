/-
  Annex D.9 (SvelteAsync), package 04-state-12: the requirements of `$state.eager` on the client
  (sec-state-eager-runtime-client).
-/
import SvelteAsync.Pkg04State12Eval
import SvelteAsync.Pkg04State12Ids

namespace SvelteAsync.Pkg04State12

open SvelteReactivity (Sig)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## What a reaction shows -/

/-- A reaction exists exactly when the content is inserted and its condition holds in the current view, and what it recorded is
  what a run in the present state gives. -/
def Fresh (A : App V) (st : St V) (x : Rx V) (o : Option (RSt V)) : Prop :=
  (o = none ↔ (st.dom.isNone || !x.shown (cur A st)) = true) ∧ ∀ r, o = some r → r.last = x.code.run true (cur A st) (lat A st)

theorem rxStep_fresh (A : App V) (st : St V) (x : Rx V) (old : Option (RSt V))
    (h : ∀ r, old = some r → ∃ c l, r.last = x.code.run true c l) : Fresh A st x (rxStep A st x old) := by
  unfold rxStep commitPhase Fresh
  cases hd : (st.dom.isNone || !x.shown (cur A st)) with
  | true => cases old <;> simp [eagerPhase]
  | false =>
    cases old with
    | none => simp [eagerPhase, runRx]
    | some r =>
      obtain ⟨c, l, hr⟩ := h r rfl
      simp only [eagerPhase, Bool.false_eq_true, ite_false]
      by_cases hc : cons (cur A st) r.last.deps = true
      · rw [ite_eq_left hc]
        simp only [beq_self_eq_true, Bool.and_true]
        by_cases hq : queued A st r = true
        · simp [hq, runRx]
        · rw [ite_eq_right hq]
          refine ⟨by simp, fun r' hr' => ?_⟩
          cases hr'
          rw [hr]
          rw [hr] at hc
          refine (run_congr x.code hc ?_).symm
          simp only [queued, hr] at hq
          simpa using hq
      · rw [ite_eq_right hc]
        have : ((r.runs + 1) == r.runs) = false := by simp
        simp [runRx, this]

/-- **In every reachable state, what a reaction shows is what a run in that state gives**, with the current view and the latest
  values: no reaction shows a value that has gone out of date. -/
theorem reach_fresh (A : App V) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) : Reach A es.st ∧ ∀ i, Fresh A es.st (T i) (es.rs i) := by
  induction h with
  | init => exact ⟨.init, fun i => rxStep_fresh A (init A) (T i) none (fun r hr => by cases hr)⟩
  | step e _ ih => exact ⟨.step e ih.1, fun i => rxStep_fresh A _ _ _ (fun r hr => ⟨_, _, (ih.2 i).2 r hr⟩)⟩

/-! ## state.eager.outside-reaction -/

theorem runH_plain (A : App V) : ∀ (ss : List (Stm V)) (h : HRes V), runH A (ss.map Stm.plain) h = runH A ss h ∧ (runH A ss h).effs = h.effs
  | [], _ => ⟨rfl, rfl⟩
  | .set i c :: ss, h => by
    have h1 := plain_outside (ov A h.src) (ov A h.src) c
    have h2 := plain_outside (ov A h.src) (ov A h.src) c.plain
    have h3 : c.plain.plain.run false (ov A h.src) (ov A h.src) = c.plain.run false (ov A h.src) (ov A h.src) := by
      have := bindless c; rw [this]
    simp only [List.map_cons, Stm.plain, runH]
    rw [h1, h2, h3]
    cases (c.plain.run false (ov A h.src) (ov A h.src)).out with
    | ok v => simp only [List.append_nil]; exact runH_plain A ss _
    | error x => simp
  | .log c :: ss, h => by
    have h1 := plain_outside (ov A h.src) (ov A h.src) c
    have h2 := plain_outside (ov A h.src) (ov A h.src) c.plain
    have h3 : c.plain.plain.run false (ov A h.src) (ov A h.src) = c.plain.run false (ov A h.src) (ov A h.src) := by
      have := bindless c; rw [this]
    simp only [List.map_cons, Stm.plain, runH]
    rw [h1, h2, h3]
    cases (c.plain.run false (ov A h.src) (ov A h.src)).out with
    | ok v => simp only [List.append_nil]; exact runH_plain A ss _
    | error x => simp
where
  bindPlain (k : V → Code V) (hk : ∀ v, (k v).plain = k v) : ∀ e : Arg V, (e.bind k).plain = e.bind k
    | .ret v => hk v
    | .throw _ => rfl
    | .read s f => by simp only [Arg.bind, Code.plain]; congr 1; funext v; exact bindPlain k hk (f v)
  bindless : ∀ c : Code V, c.plain.plain = c.plain
    | .ret _ => rfl
    | .throw _ => rfl
    | .read s k => by simp only [Code.plain]; congr 1; funext v; exact bindless (k v)
    | .eager e k => by rw [Code.plain]; exact bindPlain _ (fun v => bindless (k v)) e

/-- **Outside a reaction, `$state.eager(e)` is the value of `e`** (state.eager.outside-reaction). For code in an event handler
  or at the top level of a script: evaluating `$state.eager(e)` and going on with its value is evaluating `e` and going on, for the
  value as for an exception, whatever the latest values are; nothing is recorded, so no eager effect exists. And a whole
  handler, with every write and every logged value, does the same as with `e` in the place of each `$state.eager(e)`. -/
theorem outside_reaction (A : App V) (o l : Sig → V) (e : Arg V) (k : V → Code V) (ss : List (Stm V)) (h : HRes V) :
    ((Code.eager e .ret).run false o l = ⟨e.eval o, [], []⟩) ∧
    ((Code.eager e k).run false o l = ⟨((e.bind k).run false o l).out, [], []⟩) ∧
    runH A ss h = runH A (ss.map Stm.plain) h ∧ (runH A ss h).effs = h.effs := by
  refine ⟨?_, ?_, (runH_plain A ss h).1.symm, (runH_plain A ss h).2⟩
  · rw [run_eager]; simp only [evalEager, Bool.false_eq_true, ite_false]
    cases e.eval o <;> simp [Code.run]
  · rw [bind_out, run_eager]; simp only [evalEager, Bool.false_eq_true, ite_false]
    cases e.eval o with
    | ok v => simp [plain_outside o l (k v)]
    | error _ => rfl

/-! ## state.eager.no-pending -/

/-- **Without a pending batch, `$state.eager(e)` is `e`** (state.eager.no-pending): in every reachable state in which no batch
  other than forks is open, every reaction shows what its code computes from the current values with `e` in the place of each
  `$state.eager(e)`. As this holds after every input, the value is updated when the state that `e` reads changes. -/
theorem no_pending (A : App V) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) (hn : ∀ b ∈ es.st.bs, b.fork = true) (i : Nat) :
    (es.rs i = none ↔ (es.st.dom.isNone || !(T i).shown (cur A es.st)) = true) ∧
    ∀ r, es.rs i = some r → r.last.out = ((T i).code.plain.run true (cur A es.st) (cur A es.st)).out := by
  obtain ⟨_, hf⟩ := reach_fresh A T h
  refine ⟨(hf i).1, fun r hr => ?_⟩
  have : lat A es.st = cur A es.st := by unfold lat cur; rw [eagerSrc_settled A hn]
  rw [(hf i).2 r hr, this, plain_same]

/-- **The value follows a change** (state.eager.no-pending): an update that writes `v` to the source `i` and leaves no batch pending makes
  every template expression `$state.eager(e)` that is there show the value of `e` for the new value of `i`. -/
theorem no_pending_updated (A : App V) (hA : A.variant = .model) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) {t : Nat} (ht : es.st.clock ≤ t)
    (ws : List (Nat × V)) (hn : ∀ b ∈ (estep A T es (.update t ws)).st.bs, b.fork = true) {j : Nat} {e : Arg V} (hj : (T j).code = .eager e .ret)
    {r : RSt V} (hr : (estep A T es (.update t ws)).rs j = some r) :
    ∃ σ : Nat → V, (∀ i v, (i, v) ∈ dedup ws → σ i = v) ∧ (∀ i, (∀ v, (i, v) ∉ dedup ws) → σ i = eagerSrc A es.st i) ∧
      cur A (estep A T es (.update t ws)).st = ov A σ ∧ r.last.out = e.eval (ov A σ) := by
  have hR := (reach_fresh A T h).1
  have he : eagerSrc A (step A es.st (.update t ws)) = sigma A (step A es.st (.update t ws)) := eagerSrc_settled A hn
  refine ⟨sigma A (step A es.st (.update t ws)), fun i v hi => he ▸ eagerSrc_written A hA hR ht ws hi,
    fun i hi => he ▸ eagerSrc_other A hA hR ht ws hi, rfl, ?_⟩
  rw [(no_pending A T (.step _ h) hn j).2 r hr, hj, Code.plain, bind_out]
  have hc : ov A (sigma A (step A es.st (.update t ws))) = cur A (estep A T es (.update t ws)).st := rfl
  rw [hc]
  cases e.eval (cur A (estep A T es (.update t ws)).st) <;> rfl

/-! ## state.eager.pending -/

/-- **`$state.eager` does not wait** (state.eager.pending). An update writes `ws` and its batch waits for async work after the
  flush (`Waits`). Then the current view is that of before; the same reactions are there; a template expression `$state.eager(e)` shows the
  value of `e` for the values written; and a reaction without `$state.eager` is untouched, it has not even run. -/
theorem pending_shows (A : App V) (hA : A.variant = .model) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) {t : Nat} (ht : es.st.clock ≤ t)
    (ws : List (Nat × V)) (hw : Waits (estep A T es (.update t ws)).st t) :
    ∃ σ : Nat → V, (∀ i v, (i, v) ∈ dedup ws → σ i = v) ∧ (∀ i, (∀ v, (i, v) ∉ dedup ws) → σ i = eagerSrc A es.st i) ∧
      cur A (estep A T es (.update t ws)).st = cur A es.st ∧
      ∀ j, ((estep A T es (.update t ws)).rs j = none ↔ es.rs j = none) ∧
        ((T j).code.Plain → (estep A T es (.update t ws)).rs j = es.rs j) ∧
        ∀ r, (estep A T es (.update t ws)).rs j = some r → ∀ e k v, (T j).code = .eager e k → e.eval (ov A σ) = .ok v →
          r.last.out = ((k v).run true (cur A es.st) (ov A σ)).out := by
  obtain ⟨hR, hF⟩ := reach_fresh A T h
  obtain ⟨_, hF'⟩ := reach_fresh A T (.step (.update t ws) h)
  obtain ⟨hd, hdom, _⟩ := update_waits A hA hR ht ws hw
  have hcur : cur A (estep A T es (.update t ws)).st = cur A es.st := by
    show ov A (sigma A (step A es.st (.update t ws))) = _
    unfold sigma; rw [hd]; rfl
  have hd' : (estep A T es (.update t ws)).st.dom = es.st.dom := hdom
  refine ⟨eagerSrc A (step A es.st (.update t ws)), fun i v hi => eagerSrc_written A hA hR ht ws hi,
    fun i hi => eagerSrc_other A hA hR ht ws hi, hcur, fun j => ⟨?_, fun hp => ?_, fun r hr e k v hj hv => ?_⟩⟩
  · rw [(hF' j).1, (hF j).1, hcur, hd']
  · show rxStep A (step A es.st (.update t ws)) (T j) (es.rs j) = es.rs j
    have hc2 : cur A (step A es.st (.update t ws)) = cur A es.st := hcur
    have hd2 : (step A es.st (.update t ws)).dom = es.st.dom := hdom
    unfold rxStep commitPhase
    rw [hc2, hd2]
    cases ho : es.rs j with
    | none => rw [ite_eq_left ((hF j).1.mp ho)]; rfl
    | some r =>
      have h1 : ¬ (es.st.dom.isNone || !(T j).shown (cur A es.st)) = true := fun hx => by
        rw [(hF j).1.mpr hx] at ho; cases ho
      have h2 := (hF j).2 r ho
      have h3 : cons (cur A es.st) r.last.deps = true := by rw [h2]; exact (run_self _ _ _).1
      have h4 : queued A (step A es.st (.update t ws)) r = false := by
        unfold queued; rw [h2, (plain_run _ _ (lat A es.st) _ hp).2]; rfl
      rw [ite_eq_right h1]
      simp [eagerPhase, h3, h4]
  · rw [(hF' j).2 r hr, hj, hcur, eager_out]
    show (match (evalEager true (cur A es.st) (ov A (eagerSrc A (step A es.st (.update t ws)))) e).out with | .ok v => _ | .error x => _) = _
    simp only [evalEager, ite_true, hv]
    rfl

/-- **Until the batch is committed** (state.eager.pending): in every reachable state in which the batch of an update still waits, whatever has
  happened since, the current view, in which the other expressions are evaluated, is that of committed writes only, and none of
  them is a write of that batch; while `$state.eager(e)` shows the value of `e` for the latest write of each source. -/
theorem pending_until (A : App V) (hA : A.variant = .model) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) {t : Nat} (hw : Waits es.st t) :
    (∀ w ∈ es.st.done, w.bid ≠ t) ∧ cur A es.st = ov A (srcVal A.init es.st.done) ∧
    (∀ j r, es.rs j = some r → (T j).code.Plain → ∀ l, r.last.out = ((T j).code.run true (cur A es.st) l).out) ∧
    ∀ j r e v, es.rs j = some r → (T j).code = .eager e .ret → e.eval (lat A es.st) = .ok v → r.last.out = .ok v := by
  obtain ⟨hR, hF⟩ := reach_fresh A T h
  refine ⟨waits_hidden A hA hR hw, rfl, fun j r hr hp l => ?_, fun j r e v hr hj hv => ?_⟩
  · rw [(hF j).2 r hr, (plain_run _ _ l _ hp).1]
  · rw [(hF j).2 r hr, hj, eager_out]; simp only [evalEager, ite_true, hv]; rfl

/-- **`$state.eager` at any position of a reaction** (state.eager.pending, state.eager.failed-read): in every reachable state, a reaction shows, and
  depends on, what the ordinary code `known` gives in the current view: its code with each `$state.eager(e)` replaced by the value of `e`
  for the latest values, or by `e` itself if `e` throws for them. So an exception is an error of the reaction only if that code throws it. -/
theorem every_position (A : App V) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) {j : Nat} {r : RSt V} (hr : es.rs j = some r) (l : Sig → V) :
    r.last.out = (((T j).code.known (lat A es.st)).run true (cur A es.st) l).out ∧
    r.last.deps = (((T j).code.known (lat A es.st)).run true (cur A es.st) l).deps ∧ ((T j).code.known (lat A es.st)).Plain := by
  rw [((reach_fresh A T h).2 j).2 r hr]
  have := run_known (cur A es.st) (lat A es.st) l (T j).code
  exact ⟨this.1, this.2, known_plain _ _⟩

/-- `pending_shows` for `$state.eager` at any position: while the batch of an update waits, each `$state.eager(e)` of a reaction gives the
  value of `e` for the values written (or, if `e` throws for them, is `e` in the view of before), and everything else that the reaction
  reads has the values of before the update. -/
theorem pending_position (A : App V) (hA : A.variant = .model) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) {t : Nat} (ht : es.st.clock ≤ t)
    (ws : List (Nat × V)) (hw : Waits (estep A T es (.update t ws)).st t) :
    ∃ σ : Nat → V, (∀ i v, (i, v) ∈ dedup ws → σ i = v) ∧ (∀ i, (∀ v, (i, v) ∉ dedup ws) → σ i = eagerSrc A es.st i) ∧
      ∀ j r, (estep A T es (.update t ws)).rs j = some r → ∀ l, r.last.out = (((T j).code.known (ov A σ)).run true (cur A es.st) l).out := by
  have hR := (reach_fresh A T h).1
  obtain ⟨_, _, _, hcur, _⟩ := pending_shows A hA T h ht ws hw
  refine ⟨eagerSrc A (step A es.st (.update t ws)), fun i v hi => eagerSrc_written A hA hR ht ws hi, fun i hi => eagerSrc_other A hA hR ht ws hi,
    fun j r hr l => ?_⟩
  have := (every_position A T (.step (.update t ws) h) hr l).1
  rw [hcur] at this
  exact this

/-! ## state.eager.failed-read -/

/-- **An exception of the evaluation with the latest values is ignored** (state.eager.failed-read): when `e` throws with the latest values, the
  reaction shows, and depends on, what `e` as an ordinary expression in the current view and the rest of the code give; so a
  template expression `$state.eager(e)` fails exactly when that second evaluation does. -/
theorem failed_read (A : App V) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) {j : Nat} {r : RSt V} (hr : es.rs j = some r)
    {e : Arg V} {k : V → Code V} (hj : (T j).code = .eager e k) {x : V} (hx : e.eval (lat A es.st) = .error x) :
    r.last.out = ((e.bind k).run true (cur A es.st) (lat A es.st)).out ∧ r.last.deps = ((e.bind k).run true (cur A es.st) (lat A es.st)).deps ∧
    (k = .ret → r.last.out = e.eval (cur A es.st)) := by
  have hf := ((reach_fresh A T h).2 j).2 r hr
  rw [hj, failed_run _ _ _ _ _ hx] at hf
  refine ⟨by rw [hf], by rw [hf], fun hk => ?_⟩
  rw [hf]; subst hk
  simp only [bind_out]
  cases e.eval (cur A es.st) <;> rfl

/-- **Content that a pending batch is about to remove stays unchanged** (state.eager.failed-read): nothing was pending, an update waits for async
  work, and `e` throws for the values that it has written. The content with the template expression `$state.eager(e)` is still there, and shows the
  value of before. -/
theorem failed_unchanged (A : App V) (hA : A.variant = .model) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) (hn : ∀ b ∈ es.st.bs, b.fork = true)
    {t : Nat} (ht : es.st.clock ≤ t) (ws : List (Nat × V)) (hw : Waits (estep A T es (.update t ws)).st t) {j : Nat} {r : RSt V} (hr : es.rs j = some r)
    {e : Arg V} (hj : (T j).code = .eager e .ret) {x : V} (hx : e.eval (lat A (estep A T es (.update t ws)).st) = .error x) :
    ∃ r', (estep A T es (.update t ws)).rs j = some r' ∧ r'.last.out = r.last.out := by
  obtain ⟨σ, _, _, hcur, hall⟩ := pending_shows A hA T h ht ws hw
  cases hr' : (estep A T es (.update t ws)).rs j with
  | none => rw [(hall j).1.mp hr'] at hr; cases hr
  | some r' =>
    refine ⟨r', rfl, ?_⟩
    rw [(failed_read A T (.step _ h) hr' hj hx).2.2 rfl, hcur, (no_pending A T h hn j).2 r hr, hj, Code.plain, bind_out]
    cases e.eval (cur A es.st) <;> rfl

/-! ## state.eager.once -/

/-- **An input runs a reaction at most once** (state.eager.once), however it reads the state that changed; and not at all when nothing
  changed that it read. -/
theorem at_most_once (A : App V) (T : Nat → Rx V) (es : ESt V) (e : Event V) {j : Nat} {r r' : RSt V} (hr : es.rs j = some r)
    (hr' : (estep A T es e).rs j = some r') :
    (r' = r ∨ r'.runs = r.runs + 1) ∧
    (cons (cur A (estep A T es e).st) r.last.deps = true → r.last.effs.all (cons (lat A (estep A T es e).st)) = true → r' = r) := by
  have h1 : rxStep A (step A es.st e) (T j) (some r) = some r' := by rw [← hr]; exact hr'
  show _ ∧ (cons (cur A (step A es.st e)) _ = _ → List.all _ (cons (lat A (step A es.st e))) = _ → _)
  unfold rxStep commitPhase at h1
  split at h1
  · cases h1
  · simp only at h1
    by_cases hc : cons (cur A (step A es.st e)) r.last.deps = true
    · rw [ite_eq_left hc] at h1
      simp only [eagerPhase, beq_self_eq_true, Bool.and_true] at h1
      by_cases hq : queued A (step A es.st e) r = true
      · rw [ite_eq_left hq] at h1; cases h1
        refine ⟨Or.inr rfl, fun _ h2 => ?_⟩
        simp [queued, h2] at hq
      · rw [ite_eq_right hq] at h1; cases h1; exact ⟨Or.inl rfl, fun _ _ => rfl⟩
    · rw [ite_eq_right hc] at h1
      have : ((r.runs + 1) == r.runs) = false := by simp
      simp only [eagerPhase, runRx, this, Bool.and_false, Bool.false_eq_true, ite_false] at h1
      cases h1
      exact ⟨Or.inr rfl, fun h2 => absurd h2 hc⟩

/-- **A change that a reaction reads both directly and through `$state.eager` runs it only once** (state.eager.once): an update writes a new value `v` to the
  source `i`, which the reaction read directly, and its batch has no pending work, so that it does not wait after the flush. If the reaction is
  still there, it has run exactly once, and that run read `v`, directly and through `$state.eager`. -/
theorem once (A : App V) (hA : A.variant = .model) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) {t : Nat} (ht : es.st.clock ≤ t)
    (ws : List (Nat × V)) (hw : ¬ Waits (estep A T es (.update t ws)).st t) {i : Nat} {v : V} (hi : (i, v) ∈ dedup ws)
    (hv : sigma A es.st i ≠ v) {j : Nat} {r r' : RSt V} (hr : es.rs j = some r) {u : V} (hd : (Sig.src i, u) ∈ r.last.deps)
    (hr' : (estep A T es (.update t ws)).rs j = some r') :
    r'.runs = r.runs + 1 ∧
    ∃ σ σ' : Nat → V, σ i = v ∧ σ' i = v ∧ r'.last = (T j).code.run true (ov A σ) (ov A σ') := by
  obtain ⟨hR, hF⟩ := reach_fresh A T h
  have hF' := (reach_fresh A T (.step (.update t ws) h)).2 j
  have hs : sigma A (step A es.st (.update t ws)) i = v := sigma_written A hA hR ht ws hw hi
  refine ⟨?_, sigma A (step A es.st (.update t ws)), eagerSrc A (step A es.st (.update t ws)), hs, eagerSrc_written A hA hR ht ws hi, hF'.2 r' hr'⟩
  have hsrc : ∀ s : Nat → V, ov A s (.src i) = s i := fun s => by simp [ov, SvelteReactivity.trueVal]
  have h0 : cons (cur A es.st) r.last.deps = true := by rw [(hF j).2 r hr]; exact (run_self _ _ _).1
  have h1 : sigma A es.st i = u := by have := (cons_iff _ _).mp h0 _ hd; simpa [cur, hsrc] using this
  have hc : ¬ cons (cur A (step A es.st (.update t ws))) r.last.deps = true := by
    intro hc
    have := (cons_iff _ _).mp hc _ hd
    simp only [cur, hsrc] at this
    exact hv (h1.trans (this.symm.trans hs))
  rcases (at_most_once A T es (.update t ws) hr hr').1 with h2 | h2
  · subst h2
    refine absurd ?_ hc
    rw [hF'.2 r' hr']; exact (run_self _ _ _).1
  · exact h2

/-- `once` for every signal that a reaction reads directly, a derived as well as a source: when an input changes the value of one of them in the
  current view, the reaction, if it is still there, has run exactly once, whatever it reads through `$state.eager`, and with the present values. -/
theorem once_signal (A : App V) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) (e : Event V) {j : Nat} {r r' : RSt V} (hr : es.rs j = some r)
    {s : Sig} {u : V} (hd : (s, u) ∈ r.last.deps) (hc : cur A (estep A T es e).st s ≠ cur A es.st s) (hr' : (estep A T es e).rs j = some r') :
    r'.runs = r.runs + 1 ∧ r'.last = (T j).code.run true (cur A (estep A T es e).st) (lat A (estep A T es e).st) := by
  have hF := ((reach_fresh A T h).2 j).2 r hr
  have hF' := ((reach_fresh A T (.step e h)).2 j).2 r' hr'
  refine ⟨((at_most_once A T es e hr hr').1).resolve_left (fun h2 => hc ?_), hF'⟩
  subst h2
  have h0 := (cons_iff _ _).mp (show cons (cur A es.st) r'.last.deps = true by rw [hF]; exact (run_self _ _ _).1) _ hd
  have h1 := (cons_iff _ _).mp (show cons (cur A (estep A T es e).st) r'.last.deps = true by rw [hF']; exact (run_self _ _ _).1) _ hd
  exact h1.trans h0.symm

/-! ## Handlers -/

theorem dedup_snoc (i j : Nat) (u v : V) : ∀ ws : List (Nat × V),
    (i, u) ∈ dedup (ws ++ [(j, v)]) ↔ (i = j ∧ u = v) ∨ (i ≠ j ∧ (i, u) ∈ dedup ws)
  | [] => by simp [dedup]
  | (a, b) :: ws => by
    have ih := dedup_snoc i j u v ws
    simp only [List.cons_append, dedup, List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
    by_cases h1 : (ws.any (fun q => decide (q.1 = a))) = true
    · simp [h1, ih]
    · by_cases h2 : j = a
      · subst h2
        simp only [h1, or_true, ite_true, ih, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (h | ⟨h, h'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h, Or.inr h'⟩
        · rintro (h | ⟨h, ⟨h', _⟩ | h'⟩)
          · exact Or.inl h
          · exact absurd h' h
          · exact Or.inr ⟨h, h'⟩
      · simp only [h1, h2, or_self, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq, ih]
        constructor
        · rintro (⟨rfl, rfl⟩ | h | ⟨h, h'⟩)
          · exact Or.inr ⟨fun h => h2 h.symm, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, Or.inr h'⟩
        · rintro (h | ⟨h, h' | h'⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h'
          · exact Or.inr (Or.inr ⟨h, h'⟩)

theorem runH_src (A : App V) (base : Nat → V) : ∀ (ss : List (Stm V)) (h : HRes V),
    (∀ i, (∀ v, (i, v) ∈ dedup h.ws → h.src i = v) ∧ ((∀ v, (i, v) ∉ dedup h.ws) → h.src i = base i)) →
    ∀ i, (∀ v, (i, v) ∈ dedup (runH A ss h).ws → (runH A ss h).src i = v) ∧ ((∀ v, (i, v) ∉ dedup (runH A ss h).ws) → (runH A ss h).src i = base i)
  | [], _, hi => hi
  | .set j c :: ss, h, hi => by
    simp only [runH]
    split
    · next u _ =>
      refine runH_src A base ss _ (fun i => ⟨fun v hv => ?_, fun hv => ?_⟩)
      · rcases (dedup_snoc i j v u h.ws).mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · simpa [h1] using (hi i).1 v h2
      · by_cases h1 : i = j
        · exact absurd ((dedup_snoc i j u u h.ws).mpr (Or.inl ⟨h1, rfl⟩)) (hv u)
        · have := (hi i).2 (fun v hv' => hv v ((dedup_snoc i j v u h.ws).mpr (Or.inr ⟨h1, hv'⟩)))
          simpa [h1] using this
    · exact hi
  | .log c :: ss, h, hi => by
    simp only [runH]
    split
    · exact runH_src A base ss _ hi
    · exact hi

/-- After an event handler and the flush of its batch, whether the batch waits or not, the latest values, which `$state.eager`
  reads, are the values that the handler has left (state.eager.pending). -/
theorem handler_latest (A : App V) (hA : A.variant = .model) (T : Nat → Rx V) {es : ESt V} (h : EReach A T es) {t : Nat} (ht : es.st.clock ≤ t)
    (ss : List (Stm V)) : EReach A T (hstep A T es t ss).1 ∧ lat A (hstep A T es t ss).1.st = ov A (hstep A T es t ss).2.src := by
  refine ⟨.step _ h, congrArg (ov A) (funext fun i => ?_)⟩
  have hR := (reach_fresh A T h).1
  have hs := runH_src A (eagerSrc A es.st) ss (hstart (eagerSrc A es.st)) (fun i => ⟨by simp [hstart, dedup], fun _ => rfl⟩) i
  show eagerSrc A (step A es.st (.update t (runH A ss (hstart (eagerSrc A es.st))).ws)) i = _
  by_cases hx : ∃ v, (i, v) ∈ dedup (runH A ss (hstart (eagerSrc A es.st))).ws
  · obtain ⟨v, hv⟩ := hx
    rw [eagerSrc_written A hA hR ht _ hv]; exact (hs.1 v hv).symm
  · have hx' : ∀ v, (i, v) ∉ dedup (runH A ss (hstart (eagerSrc A es.st))).ws := fun v hv => hx ⟨v, hv⟩
    rw [eagerSrc_other A hA hR ht _ hx']; exact (hs.2 hx').symm

end SvelteAsync.Pkg04State12
