/-
  Annex D.9 (SvelteAsync), the connected models of the extended machine (sec-annex-d-async-int):
  the document during the hydration of components with async work in the root content and with
  script steps (sec-async-hydration; async.hydrate.resolved, async.hydrate.pending).

  `ExtHydrate.lean` proves the DOM of the client during hydration for components whose root unit
  has no async work of its own (`RootFree`). With async work in the root content (an `await`
  expression outside the boundaries with a `pending` snippet, an async derived or a top-level
  `await` of the instance script, which make script steps), the client does not show the root
  content until that work has settled (`dom` is `none`); meanwhile, hydration keeps the server's
  nodes in the document (async.hydrate.resolved: "the existing elements are kept"). The document
  during hydration (`hdoc`) is therefore the server output while the client shows nothing, and the
  client's DOM once it shows the root content.

  The theorems hold for every program and every order in which the client's runs settle with the
  server's outcomes (`HReach`): the document is, at every state, the template rendered with the
  server values, where every boundary with a `pending` snippet that has not shown its content shows
  its snippet; while no such boundary has shown its content, it is the server output itself, so
  taking over the root content replaces no node and shows no value that differs from the server's
  (no mismatch); and it changes only when a unit shows its content.

  Nodes are not modelled: "the existing elements are kept" is expressed by equality of the
  document with the server output, token by token, at every state.

  What holds by construction: `hval` gives the expressions of the root content the server value
  until the root content shows, and the client's runs settle with the server's outcomes (`HReach`),
  so a mismatch cannot be expressed and `int_hydrate_server` is a congruence of `renderT`. The
  substance is `hydrate_held_val` (the client's requests, and so its outcomes, are the server's, by
  strong induction over the expressions) and `int_hydrate_agrees` (the document is the machine's
  DOM once the root content shows). `hrev`, the units that show their content during hydration, is
  an overlay for the document only, taken from the behaviour of the reference implementation in the
  generated tests: the machine itself (`st.rev`, `dom`, the pending counts) still reveals units only
  after the root unit (sec-annex-d-async-ext-simplifications, "Hydration order").
-/
import SvelteAsync.ExtHydrate

namespace SvelteAsync.Full.Conn

open SvelteAsync.Full

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- When the client shows the root content during hydration, its DOM is the template rendered with
  the server values (sec-async-hydration; this is `ext_hydrate_dom` without `RootFree`, given that
  the root content shows). -/
theorem hydrate_dom_shown {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (h0 : 0 ∈ st.rev) :
    dom A st = some (renderT A.snip (KS A out) (svals A out) (fun B => decide (B ∈ st.rev)) A.tmpl 0) := by
  obtain ⟨hR, hI⟩ := hreach_inv hA h
  have I := reach_inv hA hR
  have hsig : sigma A st = A.init := by funext i; simp [sigma, hI.done, srcVal, latest]
  simp only [dom, h0, ↓reduceIte, Option.some.injEq]
  apply renderT_congr_R I.base.revTop h0 _ _ A.tmpl 0 [] [] rfl (by simp) hA.tmpl
  · intro key hk
    cases key with
    | sig x => simp [K, KS, hsig]
    | asy k =>
      obtain ⟨hkn, hkr⟩ := hk k rfl
      obtain ⟨c, hc, hv⟩ := ext_hydrate_values hA h k hkn hkr
      simp [K, KS, hc, hv, hkn]
  · intro j hj hjr
    obtain ⟨c, hc, hv⟩ := ext_hydrate_values hA h j hj hjr
    simp [svals, hc, hv, hj]

/-- The server output is the template rendered with the server values where only the root shows
  its content (async.ssr.await-render, async.ssr.pending). -/
theorem ssrAwait_eq {A : App V} (hA : A.WF) (out : Nat → V → V) :
    ssrAwait A out = renderT A.snip (KS A out) (svals A out) (fun B => decide (B ∈ [0])) A.tmpl 0 := by
  unfold ssrAwait
  have hrevd' : (fun B : Nat => B == 0) = fun B => decide (B ∈ [0]) := by
    funext B; simp only [List.mem_singleton]; cases B <;> rfl
  rw [hrevd']
  apply renderT_congr_R (R := [0]) (by simp) (by simp) (fun _ _ => rfl) _ A.tmpl 0 [] [] rfl (by simp) hA.tmpl
  intro j hj hjr
  simp only [List.mem_singleton] at hjr
  simp [svals, hj, hjr]

/-! ## The document of hydration -/

/-- The value of async expression `j` in the document during hydration (sec-async-hydration): its
  committed value once its unit shows its content on the client; in the root content before that,
  the server's value, whose text node hydration keeps (async.hydrate.resolved); inside a boundary
  whose server output is its `pending` snippet, the outcome of its run on the client, once settled
  (async.hydrate.pending). -/
def hval (A : App V) (out : Nat → V → V) (st : St V) (j : Nat) : Option V :=
  if A.pb j ∈ st.rev then (st.shown j).map (·.val)
  else if A.pb j = 0 then some (sval A out j)
  else (ownRun st.held j).bind (·.out)

/-- The oracle of the document during hydration: the committed source values and the values of
  `hval` (sec-async-hydration). -/
def hK (A : App V) (out : Nat → V → V) (st : St V) : Key → V
  | .sig x => ov A (sigma A st) x
  | .asy k => (hval A out st k).getD default

/-- Unit `B` shows its content during hydration, with fuel `n` (async.hydrate.pending,
  async.pending.nearest): the root content is in the document from the start (the server's
  nodes); another unit shows it once it does on the client, or once the unit that encloses it
  shows its content and the unit's own async work has settled on the client, whatever the work of
  the root content. This is what the reference implementation does in the generated tests;
  sec-createboundarycontent (step 5) does not state it for hydration, and the machine's own
  `st.rev` reveals units only after the root unit (sec-annex-d-async-ext-simplifications). -/
def hrevF (A : App V) (st : St V) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, B => decide (B = 0) || decide (B ∈ st.rev) ||
      (decide (B < A.nB) && A.unit B && ownDone A st B && hrevF A st n (A.rpar B))

/-- Unit `B` shows its content during hydration (async.hydrate.pending). -/
def hrev (A : App V) (st : St V) (B : Nat) : Bool := hrevF A st (B + 1) B

/-- The units that show their content during hydration (async.hydrate.pending). -/
def hR (A : App V) (st : St V) : List Nat := (List.range A.nB).filter (hrev A st)

/-- The document during hydration (sec-async-hydration): the template with the values of `hval`,
  where every boundary with a `pending` snippet that does not show its content during hydration
  shows its snippet. -/
def hdocH (A : App V) (out : Nat → V → V) (st : St V) : List (DTok V) :=
  renderT A.snip (hK A out st) (hval A out st) (fun B => decide (B ∈ hR A st)) A.tmpl 0

theorem hrevF_succ (A : App V) (st : St V) (n B : Nat) :
    hrevF A st (n + 1) B = (decide (B = 0) || decide (B ∈ st.rev) ||
      (decide (B < A.nB) && A.unit B && ownDone A st B && hrevF A st n (A.rpar B))) := rfl

theorem hrevF_stable {A : App V} (hA : A.WF) (st : St V) :
    ∀ n B, B + 1 ≤ n → hrevF A st n B = hrevF A st (n + 1) B
  | 0, _, h => by omega
  | n + 1, B, h => by
    rw [hrevF_succ A st n B, hrevF_succ A st (n + 1) B]
    by_cases hB : B = 0
    · simp [hB]
    · have := hA.rpar_lt B hB
      rw [hrevF_stable hA st n (A.rpar B) (by omega)]

theorem hrevF_eq {A : App V} (hA : A.WF) (st : St V) (B : Nat) :
    ∀ k, hrevF A st (B + 1 + k) B = hrev A st B
  | 0 => rfl
  | k + 1 => by
    rw [show B + 1 + (k + 1) = (B + 1 + k) + 1 by omega, ← hrevF_stable hA st _ B (by omega), hrevF_eq hA st B k]

theorem hrev_spec {A : App V} (hA : A.WF) {st : St V} {B : Nat} (h : hrev A st B = true) :
    B = 0 ∨ B ∈ st.rev ∨ (B < A.nB ∧ A.unit B = true ∧ ownDone A st B = true ∧ hrev A st (A.rpar B) = true) := by
  unfold hrev at h
  simp only [hrevF, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact .inl h
  · exact .inr (.inl h)
  · by_cases hB : B = 0
    · exact .inl hB
    · have hlt := hA.rpar_lt B hB
      have : B = A.rpar B + 1 + (B - 1 - A.rpar B) := by omega
      have h4' : hrevF A st (A.rpar B + 1 + (B - 1 - A.rpar B)) (A.rpar B) = true := by
        rw [← this]; exact h4
      rw [hrevF_eq hA st] at h4'
      exact .inr (.inr ⟨h1, h2, h3, h4'⟩)

theorem hrev_zero (A : App V) (st : St V) : hrev A st 0 = true := by simp [hrev, hrevF]

theorem hrev_of_rev (A : App V) {st : St V} {B : Nat} (h : B ∈ st.rev) : hrev A st B = true := by
  simp [hrev, hrevF, h]

theorem mem_hR {A : App V} {st : St V} {B : Nat} : B ∈ hR A st ↔ B < A.nB ∧ hrev A st B = true := by
  simp [hR]

/-- **The outcome of every settled run of hydration is the server's** (async.hydrate.resolved): in
  every state of hydration, the outcome of a settled held run of `j` is the server value of `j`:
  its request read the server values. -/
theorem hydrate_held_val {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st) :
    ∀ j, ∀ r ∈ st.held, r.rid.expr = j → ∀ v, r.out = some v → v = sval A out j := by
  obtain ⟨hR', hI⟩ := hreach_inv hA h
  have I := reach_inv hA hR'
  have hsig : sigma A st = A.init := by funext i; simp [sigma, hI.done, srcVal, latest]
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro r hr hrj v hv
    have hwf := I.base.hruns r hr
    have hblk : r.blk = false := RunWF.not_blk hwf (by rw [hv]; rfl)
    have hvo : v = out j r.req := by rw [← hrj]; exact hI.held r hr v hv
    rw [hvo, sval_eq]
    congr 1
    obtain ⟨hjn, hjr⟩ := I.base.hact r hr
    rw [hrj] at hjn hjr
    obtain ⟨r', hr', hok⟩ := I.validH j hjn hjr
    have hrr : r' = r := nodup_eq_of_expr I.base.hnd (ownRun_mem hr').1 hr (by rw [(ownRun_mem hr').2, hrj])
    subst hrr
    simp only [okHeld, hblk, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨po, hpo⟩ := hwf.2 hblk
    let o : Key → V := fun key => match key with
      | .sig x => ov A A.init x
      | .asy k => if _h : k < j then sval A out k else default
    have hP := KProg.run_reads (hA.reads r'.rid.expr) hpo
    have hcons : ∀ q ∈ r'.deps, some (o q.1) = some q.2 := by
      intro q hq
      have hq' := (cons_iff _ _).1 hok q hq
      cases hk : q.1 with
      | sig x =>
        rw [hk] at hq'
        simp only [hO, hsig, Option.some.injEq] at hq'
        simp [o, hq']
      | asy k =>
        rw [hk] at hq'
        have hkj : k < j := by have := (hP q hq k hk).1; rw [hrj] at this; exact this
        simp only [o, hkj, ↓reduceDIte, Option.some.injEq]
        simp only [hO] at hq'
        by_cases hkr : A.pb k ∈ st.rev
        · simp only [hkr, ↓reduceIte] at hq'
          obtain ⟨c, hc, hcv⟩ := ext_hydrate_values hA h k (by omega) hkr
          rw [hc] at hq'
          simp only [Option.map_some, Option.some.injEq] at hq'
          rw [← hq', hcv]
        · simp only [hkr, ↓reduceIte] at hq'
          cases ho : ownRun st.held k with
          | none => rw [ho] at hq'; cases hq'
          | some r'' =>
            rw [ho] at hq'
            simp only at hq'
            have ⟨hm, he⟩ := ownRun_mem ho
            exact (ih k hkj r'' hm he q.2 hq').symm
    have hrun := KProg.run_cons (po' := fun k => some (o k)) hpo hcons
    rw [hrj] at hrun
    exact (KProg.run_total_eq hrun).trans rfl

/-- The values of the document during hydration are the server's, for every unit that shows its
  content during hydration (async.hydrate.resolved). -/
theorem hval_server {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    {j : Nat} (hj : j < A.nA) (hr : hrev A st (A.pb j) = true) : hval A out st j = some (sval A out j) := by
  obtain ⟨hR', _⟩ := hreach_inv hA h
  unfold hval
  by_cases h1 : A.pb j ∈ st.rev
  · obtain ⟨c, hc, hv⟩ := ext_hydrate_values hA h j hj h1
    simp [h1, hc, hv]
  · by_cases h0 : A.pb j = 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h0)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h0)]
      rcases hrev_spec hA hr with h2 | h2 | ⟨_, _, hown, _⟩
      · exact absurd h2 h0
      · exact absurd h2 h1
      · have := hown
        simp only [ownDone, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, decide_eq_false_iff_not] at this
        rcases this j hj with h3 | h3
        · exact absurd rfl h3
        · cases ho : ownRun st.held j with
          | none => rw [ho] at h3; cases h3
          | some r =>
            rw [ho] at h3
            simp only at h3
            cases hout : r.out with
            | none => rw [hout] at h3; cases h3
            | some v =>
              have ⟨hm, he⟩ := ownRun_mem ho
              simp [hout, hydrate_held_val hA h j r hm he v hout]

/-- **The document during hydration** (async.hydrate.resolved, async.hydrate.pending,
  sec-async-hydration): for every program, with async work in the root content and script steps,
  in every state of hydration and for every order in which the client's runs settle with the
  server's outcomes, the document is the template rendered with the server values, where every
  boundary with a `pending` snippet that does not show its content during hydration shows its
  snippet: no value shown differs from the server's (no mismatch), including the values computed by
  the client for the boundaries that show their content before the root content's async work has
  settled. -/
theorem int_hydrate_doc {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st) :
    hdocH A out st = renderT A.snip (KS A out) (svals A out) (fun B => decide (B ∈ hR A st)) A.tmpl 0 := by
  obtain ⟨hR', hI⟩ := hreach_inv hA h
  have I := reach_inv hA hR'
  have hsig : sigma A st = A.init := by funext i; simp [sigma, hI.done, srcVal, latest]
  have hT : ∀ B ∈ hR A st, B = 0 ∨ A.rpar B ∈ hR A st := by
    intro B hB
    obtain ⟨hBn, hBr⟩ := mem_hR.1 hB
    rcases hrev_spec hA hBr with h0 | h1 | ⟨_, _, _, h2⟩
    · exact .inl h0
    · rcases I.base.revTop B h1 with h3 | h3
      · exact .inl h3
      · exact .inr (mem_hR.2 ⟨(I.base.revU _ h3).1, hrev_of_rev A h3⟩)
    · by_cases hB0 : B = 0
      · exact .inl hB0
      · exact .inr (mem_hR.2 ⟨by have := hA.rpar_lt B hB0; omega, h2⟩)
  have h0 : 0 ∈ hR A st := mem_hR.2 ⟨hA.root, hrev_zero A st⟩
  unfold hdocH
  apply renderT_congr_R hT h0 _ _ A.tmpl 0 [] [] rfl (by simp) hA.tmpl
  · intro key hk
    cases key with
    | sig x => simp [hK, KS, hsig]
    | asy k =>
      obtain ⟨hkn, hkr⟩ := hk k rfl
      simp [hK, KS, hval_server hA h hkn (mem_hR.1 hkr).2, hkn]
  · intro j hj hjr
    rw [hval_server hA h hj (mem_hR.1 hjr).2]
    simp [svals, hj]

/-- **Once the client shows the root content, the document is its DOM** (async.hydrate.resolved):
  for every program, in every state of hydration in which the client shows the root content, the
  units that show their content during hydration are those that show it on the client, so the
  document during hydration is the client's DOM: taking the root content over changes nothing in
  the document. -/
theorem int_hydrate_agrees {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (h0 : 0 ∈ st.rev) : dom A st = some (hdocH A out st) := by
  obtain ⟨hR', _⟩ := hreach_inv hA h
  have I := reach_inv hA hR'
  have hsame : ∀ B, B ∈ hR A st ↔ B ∈ st.rev := by
    intro B
    induction B using Nat.strongRecOn with
    | ind B ih =>
      constructor
      · intro hB
        obtain ⟨hBn, hBr⟩ := mem_hR.1 hB
        rcases hrev_spec hA hBr with h1 | h1 | ⟨h2, h3, h4, h5⟩
        · exact h1 ▸ h0
        · exact h1
        · by_cases hB0 : B = 0
          · exact hB0 ▸ h0
          · apply Classical.byContradiction
            intro hnr
            have hlt := hA.rpar_lt B hB0
            have hpr : A.rpar B ∈ st.rev := (ih _ hlt).1 (mem_hR.2 ⟨by omega, h5⟩)
            have hready : readyB A st B = true := by
              simp only [readyB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
                decide_eq_false_iff_not, Bool.or_eq_true]
              exact ⟨⟨⟨⟨h2, h3⟩, hnr⟩, .inr hpr⟩, h4⟩
            rw [I.noReady.2.2 B h2] at hready
            cases hready
      · intro hB
        exact mem_hR.2 ⟨(I.base.revU B hB).1, hrev_of_rev A hB⟩
  rw [hydrate_dom_shown hA h h0, int_hydrate_doc hA h]
  have : (fun B => decide (B ∈ st.rev)) = fun B => decide (B ∈ hR A st) := by
    funext B; exact decide_eq_decide.2 (hsame B).symm
  rw [this]

/-- **Hydration keeps the server output** (async.hydrate.resolved, async.hydrate.pending): for every
  program, in every state of hydration in which no boundary with a `pending` snippet shows its
  content during hydration, the document is the server output, token by token, whether or not the
  root content's async work or a script step is pending. This holds by construction of `hval` (the
  root content keeps the server value until it shows) and of `HReach` (the client's runs settle with
  the server's outcomes); it is a statement about the client's document, not about the server output
  of async.ssr.await-render, which `full_ssr_order` covers. -/
theorem int_hydrate_server {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (hn : ∀ B ∈ hR A st, B = 0 ∨ A.snip B = false) : hdocH A out st = ssrAwait A out := by
  rw [int_hydrate_doc hA h, ssrAwait_eq hA out]
  apply renderT_congr_revd
  intro B hs
  apply decide_eq_decide.2
  simp only [List.mem_singleton]
  constructor
  · intro hB
    rcases hn B hB with h1 | h1
    · exact h1
    · rw [h1] at hs; cases hs
  · rintro rfl
    exact mem_hR.2 ⟨hA.root, hrev_zero A st⟩

/-- **A boundary shows its content during hydration as soon as its own work has settled**
  (async.hydrate.pending, async.pending.nearest): for every program, in every state of hydration, a
  boundary with a `pending` snippet shows its content in the document exactly when it does on the
  client, or when the unit that encloses it does in the document and every async expression of its
  own has a settled run on the client; the async work of the root content and of other units does
  not delay it, and a boundary whose content reads a pending value of the root content or follows
  a pending script step waits for it (its run is blocked, `full_held_blocked_waits`). -/
theorem int_hydrate_boundary {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (_h : HReach A out st)
    {B : Nat} (hB : B < A.nB) (hB0 : B ≠ 0) :
    B ∈ hR A st ↔ B ∈ st.rev ∨ (A.unit B = true ∧ A.rpar B ∈ hR A st ∧
      ∀ j < A.nA, A.pb j = B → ∃ r, ownRun st.held j = some r ∧ r.out.isSome = true) := by
  constructor
  · intro hm
    rcases hrev_spec hA (mem_hR.1 hm).2 with h1 | h1 | ⟨_, h3, h4, h5⟩
    · exact absurd h1 hB0
    · exact .inl h1
    · refine .inr ⟨h3, mem_hR.2 ⟨by have := hA.rpar_lt B hB0; omega, h5⟩, fun j hj hpb => ?_⟩
      simp only [ownDone, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, decide_eq_false_iff_not] at h4
      rcases h4 j hj with h6 | h6
      · exact absurd hpb h6
      · cases ho : ownRun st.held j with
        | none => rw [ho] at h6; cases h6
        | some r => rw [ho] at h6; exact ⟨r, rfl, h6⟩
  · rintro (h1 | ⟨h3, h5, h4⟩)
    · exact mem_hR.2 ⟨hB, hrev_of_rev A h1⟩
    · refine mem_hR.2 ⟨hB, ?_⟩
      have hlt := hA.rpar_lt B hB0
      have hown : ownDone A st B = true := by
        simp only [ownDone, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, decide_eq_false_iff_not]
        intro j hj
        by_cases hpb : A.pb j = B
        · obtain ⟨r, hr, ho⟩ := h4 j hj hpb
          exact .inr (by rw [hr]; exact ho)
        · exact .inl hpb
      have h5' := (mem_hR.1 h5).2
      have e : B = A.rpar B + 1 + (B - 1 - A.rpar B) := by omega
      unfold hrev
      simp only [hrevF, hB, h3, hown, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      right
      have : hrevF A st B (A.rpar B) = hrev A st (A.rpar B) := by
        have key := hrevF_eq hA st (A.rpar B) (B - 1 - A.rpar B)
        rw [← e] at key
        exact key
      rw [this]; exact h5'

/-- **The document once hydration has settled** (async.hydrate.resolved, async.hydrate.pending): for
  every program, when no run is pending, the document is the template rendered with the server
  values, every boundary showing its content (`full_hydrate`). -/
theorem int_hydrate_final {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (hz : ∀ B, pendingIn A st B = 0) :
    hdocH A out st = renderT A.snip (KS A out) (svals A out) (fun B => decide (B < A.nB)) A.tmpl 0 := by
  obtain ⟨hR', _⟩ := hreach_inv hA h
  obtain ⟨_, hrev', _, _⟩ := full_effect_pending_zero hA hR' hz
  have h0 : 0 ∈ st.rev := hrev' 0 hA.root (by simp [App.unit])
  have := int_hydrate_agrees hA h h0
  rw [(full_hydrate hA h hz).2] at this
  exact (Option.some.inj this).symm.trans rfl

end SvelteAsync.Full.Conn
