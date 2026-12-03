/-
  Annex D.9 (SvelteAsync), extensions of the extended model (sec-annex-d-async-ext): the DOM of
  the client during hydration (async.hydrate.resolved, async.hydrate.pending,
  sec-annex-d-async-ext-hydrate).

  `full_hydrate` proves the DOM once hydration has settled. The theorems below prove the DOM of the
  client at every state of hydration (`HReach`: held runs settle, in any order, with the server's
  outcomes), for components whose root unit has no async work of its own (`RootFree`: every async
  expression and async derived is inside a boundary with a `pending` snippet, so there is no
  top-level `await` in the instance script and no script step). For them the root unit shows its
  content at once, and the DOM of the client is, at every state, the template rendered with the
  server values, every boundary with a `pending` snippet that has not shown its content yet showing
  its snippet; a settlement changes it only when a boundary shows its content.

  Components with async work in the root unit are not covered: the extended machine holds every
  unit until the root unit shows its content, whereas async.script.suspend and
  async.hydrate.pending show the content of a boundary that does not depend on that work as soon as
  its own work has settled (sec-annex-d-async-ext-simplifications). Hydration reuses the nodes of
  the server; the machine has no nodes, so node reuse is not expressed.
-/
import SvelteAsync.FullSSR

namespace SvelteAsync.Full

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The server values of every async expression and async derived (sec-async-server-runtime,
  sec-annex-d-async-ext-hydrate). -/
def svals (A : App V) (out : Nat → V → V) : Nat → Option V :=
  fun j => if j < A.nA then some (sval A out j) else none

/-- The root unit has no async work of its own: every async expression and async derived is inside
  a boundary with a `pending` snippet (sec-async-pending, sec-annex-d-async-ext-hydrate). -/
def RootFree (A : App V) : Prop := ∀ j < A.nA, A.pb j ≠ 0

theorem init_root {A : App V} (hA : A.WF) (hr : RootFree A) : 0 ∈ (init A).rev := by
  unfold init settle
  generalize hst : revalAll A (St.empty : St V) = st1
  have hrev : st1.rev = [] := by rw [← hst]; rfl
  have hbs : st1.bs = [] := by rw [← hst]; rfl
  have hown : ownDone A st1 0 = true := by
    unfold ownDone
    rw [List.all_eq_true]
    intro j hj
    have := hr j (List.mem_range.1 hj)
    simp [this]
  have hready : readyB A st1 0 = true := by
    simp [readyB, hA.root, App.unit, hrev, hown]
  have hfind : (List.range A.nB).find? (readyB A st1) = some 0 := by
    obtain ⟨n, hn⟩ : ∃ n, A.nB = n + 1 := ⟨A.nB - 1, by have := hA.root; omega⟩
    rw [hn, List.range_succ_eq_map]
    simp [hready]
  have hadv : advance A st1 = some (revalAll A (revealB A st1 0)) := by
    unfold advance
    have hfc : findConflict A st1 = none := by simp [findConflict, hbs]
    simp [hfc, hbs, hfind]
  have hm : ∃ n, measure A st1 = n + 1 := by
    have : 0 < ((List.range A.nB).filter (fun B => A.unit B && !(decide (B ∈ st1.rev)))).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hA.root, by simp [App.unit, hrev]⟩)
    exact ⟨measure A st1 - 1, by unfold measure; omega⟩
  obtain ⟨n, hn⟩ := hm
  rw [hn]
  simp only [stab, hadv]
  apply (follows_stab A n _).2
  apply (follows_revalAll A _).2
  simp [revealB]

/-- **The root unit shows its content from the start of hydration** (async.hydrate.resolved,
  async.initial.root-waits): when the root unit has no async work of its own, it shows its content
  in every state of hydration. (sec-annex-d-async-ext-hydrate) -/
theorem hydrate_root {A : App V} (hA : A.WF) (hr : RootFree A) {out : Nat → V → V} {st : St V}
    (h : HReach A out st) : 0 ∈ st.rev := by
  induction h with
  | init => exact init_root hA hr
  | step r _ _ _ _ ih => exact (follows_step A _ _).2 0 ih

theorem ancIn {A : App V} {R : List Nat} (hT : ∀ B ∈ R, B = 0 ∨ A.rpar B ∈ R)
    {U B : Nat} (hU : AncU A U B) : B ∈ R → U ∈ R := by
  induction hU with
  | refl => exact id
  | up hB _ ih =>
    intro h
    rcases hT _ h with h0 | hp
    · exact absurd h0 hB
    · exact ih hp

theorem curU_in {R : List Nat} {stk : List (Nat × Nat)} (hs : ∀ f ∈ stk, f.1 ∈ R) (h0 : 0 ∈ R) :
    curU stk ∈ R := by
  cases stk with
  | nil => exact h0
  | cons f _ => exact hs f (by simp)

theorem frames_tail_in {R : List Nat} {stk : List (Nat × Nat)} (hs : ∀ f ∈ stk, f.1 ∈ R) :
    ∀ f ∈ stk.tail, f.1 ∈ R := by
  cases stk with
  | nil => simp
  | cons _ _ => exact fun f hf => hs f (List.mem_cons_of_mem _ hf)

/-- The rendering of a template consistent with the program, with the units of `R` showing their
  content (`R` contains the root and is closed under enclosing units), depends only on the values
  of the signals and of the async expressions of the units of `R`. (sec-async-template-instantiation,
  sec-createboundarycontent, sec-annex-d-async-ext-hydrate) -/
theorem renderT_congr_R {A : App V} {R : List Nat} (hT : ∀ B ∈ R, B = 0 ∨ A.rpar B ∈ R) (h0 : 0 ∈ R)
    {ko ko' : Key → V} {av av' : Nat → Option V}
    (hk : ∀ key, (∀ k, key = .asy k → k < A.nA ∧ A.pb k ∈ R) → ko key = ko' key)
    (ha : ∀ j < A.nA, A.pb j ∈ R → av j = av' j) :
    ∀ (ts : List (Tok V)) (n : Nat) (top stk : List (Nat × Nat)), top.length = n →
      (∀ f ∈ stk, f.1 ∈ R) → A.TmplOK (top ++ stk) ts →
      renderT A.snip ko av (fun B => decide (B ∈ R)) ts n = renderT A.snip ko' av' (fun B => decide (B ∈ R)) ts n
  | [], _, _, _, _, _, _ => by simp [renderT]
  | t :: ts, n + 1, top, stk, hl, hs, hTm => by
    obtain ⟨f, top', rfl⟩ : ∃ f top', top = f :: top' := by
      cases top with
      | nil => simp at hl
      | cons f top' => exact ⟨f, top', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    cases t with
    | tag p =>
      simp only [renderT]
      exact renderT_congr_R hT h0 hk ha ts (n + 1) (f :: top') stk (by simp [hl]) hs hTm.2
    | aexp j =>
      simp only [renderT]
      exact renderT_congr_R hT h0 hk ha ts (n + 1) (f :: top') stk (by simp [hl]) hs hTm.2.2.2
    | openE m =>
      simp only [renderT]
      exact renderT_congr_R hT h0 hk ha ts (n + 2) (_ :: f :: top') stk (by simp [hl]) hs hTm
    | openB B =>
      simp only [renderT]
      exact renderT_congr_R hT h0 hk ha ts (n + 2) (_ :: f :: top') stk (by simp [hl]) hs hTm.2.2.2
    | closeE =>
      simp only [renderT]
      exact renderT_congr_R hT h0 hk ha ts n top' stk hl hs hTm
    | closeB =>
      simp only [renderT]
      exact renderT_congr_R hT h0 hk ha ts n top' stk hl hs hTm
  | t :: ts, 0, top, stk, hl, hs, hTm => by
    obtain rfl : top = [] := List.eq_nil_of_length_eq_zero hl
    simp only [List.nil_append] at hTm
    have hu := curU_in hs h0
    cases t with
    | tag p =>
      obtain ⟨hR, hTm⟩ := hTm
      have hev : p.eval ko = p.eval ko' := KProg.eval_congr (fun key hkey => hk key (fun k hk' =>
        ⟨(hkey k hk').1, ancIn hT (hkey k hk').2 hu⟩)) hR
      have ih := renderT_congr_R hT h0 hk ha ts 0 [] stk rfl hs hTm
      simp only [renderT, hev, ih]
    | aexp j =>
      obtain ⟨hj, hpb, _, hTm⟩ := hTm
      have ih := renderT_congr_R hT h0 hk ha ts 0 [] stk rfl hs hTm
      simp only [renderT, ha j hj (hpb ▸ hu), ih]
    | openE m =>
      have ih := renderT_congr_R hT h0 hk ha ts 0 [] _ rfl
        (fun f hf => by
          simp only [List.mem_cons] at hf
          rcases hf with rfl | hf
          · exact hu
          · exact hs f hf) hTm
      simp only [renderT, ih]
    | closeE =>
      have ih := renderT_congr_R hT h0 hk ha ts 0 [] _ rfl (frames_tail_in hs) hTm
      simp only [renderT, ih]
    | closeB =>
      have ih := renderT_congr_R hT h0 hk ha ts 0 [] _ rfl (frames_tail_in hs) hTm
      simp only [renderT, ih]
    | openB B =>
      obtain ⟨_, _, _, hTm⟩ := hTm
      by_cases hp : (A.snip B && !decide (B ∈ R)) = true
      · have ih := renderT_congr_R hT h0 hk ha ts 1 [_] stk rfl hs hTm
        simp only [renderT, hp, ↓reduceIte, ih]
      · have hp' : (A.snip B && !decide (B ∈ R)) = false := by simpa using hp
        have hfr : (if A.snip B then B else curU stk) ∈ R := by
          cases hsn : A.snip B
          · simpa using hu
          · simp only [hsn, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_false] at hp'
            simpa using hp'
        have ih := renderT_congr_R hT h0 hk ha ts 0 [] _ rfl
          (fun f hf => by
            simp only [List.mem_cons] at hf
            rcases hf with rfl | hf
            · exact hfr
            · exact hs f hf) hTm
        simp only [renderT, hp', Bool.false_eq_true, ↓reduceIte, ih]

/-- A unit shows its content only if the root unit does (sec-createboundarycontent: a unit shows
  its content once the unit that encloses it does). (sec-annex-d-async-ext-hydrate) -/
theorem rev_root {A : App V} (hA : A.WF) {st : St V} (hT : ∀ B ∈ st.rev, B = 0 ∨ A.rpar B ∈ st.rev) :
    ∀ B, B ∈ st.rev → 0 ∈ st.rev := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro hB
    rcases hT B hB with h0 | hp
    · exact h0 ▸ hB
    · by_cases hB0 : B = 0
      · exact hB0 ▸ hB
      · exact ih _ (hA.rpar_lt B hB0) hp

/-- **During hydration, every value shown by the client is the server's** (async.hydrate.resolved):
  in every state of hydration, every async expression and async derived of a unit that shows its
  content has the server value. (sec-annex-d-async-ext-hydrate) -/
theorem ext_hydrate_values {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st) :
    ∀ j < A.nA, A.pb j ∈ st.rev → ∃ c, st.shown j = some c ∧ c.val = sval A out j := by
  obtain ⟨hR, hI⟩ := hreach_inv hA h
  have I := reach_inv hA hR
  have hsig : sigma A st = A.init := by funext i; simp [sigma, hI.done, srcVal, latest]
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj hact
    obtain ⟨c, hc, _, _, heq⟩ := (full_no_torn_reads hA hR).2 j hj hact
    refine ⟨c, hc, ?_⟩
    rw [hI.shown j c hc, sval_eq, heq]
    congr 1
    unfold sreq
    apply KProg.eval_congr _ (hA.reads j)
    intro key hk
    cases key with
    | sig x => simp [K, hsig]
    | asy k =>
      obtain ⟨hkj, hanc⟩ := hk k rfl
      obtain ⟨c', hc', hv'⟩ := ih k hkj (by omega) (anc_in_rev I.base.revTop hanc hact)
      simp [K, hc', hv', hkj]

/-- **The DOM of the client during hydration** (async.hydrate.resolved, async.hydrate.pending,
  sec-async-hydration): when the root unit has no async work of its own, in every state of
  hydration, for every order in which the client's runs settle with the server's outcomes, the DOM
  of the client is the template rendered with the server values, where every boundary with a
  `pending` snippet that has not shown its content yet shows its snippet: the client never shows a
  value that differs from the server's, and it shows the content of a boundary as soon as the
  boundary shows its content. -/
theorem ext_hydrate_dom {A : App V} (hA : A.WF) (hr : RootFree A) {out : Nat → V → V} {st : St V}
    (h : HReach A out st) :
    dom A st = some (renderT A.snip (KS A out) (svals A out) (fun B => decide (B ∈ st.rev)) A.tmpl 0) := by
  obtain ⟨hR, hI⟩ := hreach_inv hA h
  have I := reach_inv hA hR
  have hsig : sigma A st = A.init := by funext i; simp [sigma, hI.done, srcVal, latest]
  have h0 := hydrate_root hA hr h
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

/-- **The server output and the client agree outside the revealed boundaries**
  (async.hydrate.pending, async.ssr.pending): when the root unit has no async work of its own, the
  server output is the template where every boundary with a `pending` snippet shows its snippet;
  in every state of hydration, the DOM of the client is that output with the content of the
  boundaries that have shown their content (`ext_hydrate_dom`), so the two differ only inside them.
  In particular, while no boundary with a `pending` snippet has shown its content, the DOM of the
  client is the server output. (sec-annex-d-async-ext-hydrate) -/
theorem ext_hydrate_server {A : App V} (hA : A.WF) (hr : RootFree A) {out : Nat → V → V} {st : St V}
    (h : HReach A out st) (hn : ∀ B ∈ st.rev, B = 0 ∨ A.snip B = false) : dom A st = some (ssrAwait A out) := by
  rw [ext_hydrate_dom hA hr h, ssrAwait]
  congr 1
  rw [renderT_congr_revd A.snip (KS A out) (svals A out) _ (fun B => decide (B ∈ [0]))
    (fun B hs => by
      by_cases hB : B ∈ st.rev
      · rcases hn B hB with rfl | h2
        · simp [hydrate_root hA hr h]
        · rw [h2] at hs; cases hs
      · have : B ≠ 0 := fun h0 => hB (h0 ▸ hydrate_root hA hr h)
        simp [hB, this]) A.tmpl 0]
  have hrevd' : (fun B : Nat => B == 0) = fun B => decide (B ∈ [0]) := by
    funext B; simp only [List.mem_singleton]; cases B <;> rfl
  rw [hrevd']
  apply renderT_congr_R (R := [0]) (by simp) (by simp) (fun _ _ => rfl) _ A.tmpl 0 [] [] rfl (by simp) hA.tmpl
  intro j hj hjr
  simp only [List.mem_singleton] at hjr
  exact absurd hjr (hr j hj)

/-- **The DOM changes only when a boundary shows its content** (async.hydrate.pending,
  async.pending.not-for-updates): when the root unit has no async work of its own, along
  hydration, a settlement changes the DOM of the client only if a unit that did not show its
  content shows it; units that show their content keep showing it.
  (sec-annex-d-async-ext-hydrate) -/
theorem ext_hydrate_changes_at_reveal {A : App V} (hA : A.WF) (hr : RootFree A) {out : Nat → V → V} {st : St V}
    (h : HReach A out st) {r : Run V} (hrh : r ∈ st.held) (hb : r.blk = false) (ho : r.out = none) :
    let st' := step A st (.resolve r.rid (out r.rid.expr r.req))
    (∀ B ∈ st.rev, B ∈ st'.rev) ∧ (dom A st' ≠ dom A st → ∃ B ∈ st'.rev, B ∉ st.rev) := by
  intro st'
  have h' : HReach A out st' := .step r h hrh hb ho
  have hmono := (full_step_wait A st (.resolve r.rid (out r.rid.expr r.req))).2
  refine ⟨hmono, fun hne => ?_⟩
  apply Classical.byContradiction
  intro hno
  apply hne
  have heq : ∀ B, B ∈ st'.rev ↔ B ∈ st.rev := by
    intro B
    constructor
    · intro h1
      by_cases hB : B ∈ st.rev
      · exact hB
      · exact absurd ⟨B, h1, hB⟩ hno
    · exact hmono B
  rw [ext_hydrate_dom hA hr h', ext_hydrate_dom hA hr h]
  have : (fun B => decide (B ∈ st'.rev)) = fun B => decide (B ∈ st.rev) := by
    funext B; exact decide_eq_decide.2 (heq B)
  rw [this]

end SvelteAsync.Full
