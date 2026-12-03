/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-fail): the failed
  state of boundaries with the destruction of their content (async.error.boundary,
  async.expr.destroyed, async.pending.destroyed-work), connected to the extended machine.

  `ExtError.lean` adds the failed boundaries to the machine, but keeps the content of a failed
  boundary and its work: a batch keeps waiting for a run inside a failed boundary. Here a failed
  boundary `B` destroys the expressions inside it (`inB B j`, a parameter, like the boundary `eb j`
  that handles the errors of `j` and the predicate `isRej` of rejections): their values are no
  longer shown (the boundary shows its `failed` snippet, `domZ`), and their pending runs are
  withdrawn (sec-createasyncexpression step 3): they stop holding up their batch or their boundary
  and stop counting for `$effect.pending()`, and their promises are no longer waited for.

  The model does not change the machine. A withdrawal is performed with the machine's own input,
  the settlement of the run (`.resolve`), with the committed value of the expression (or the
  default value), so that the state stays a reachable state of the machine and every theorem of
  the extended machine applies; that outcome is never shown and never makes a boundary fail
  (`failNowX` ignores destroyed expressions). After each input the runtime alternates: the
  boundaries that handle a committed rejection fail, then every started pending run of a destroyed
  expression is withdrawn, one at a time (`withdraw`), until no new boundary fails (`rounds`).
  Both loops have fuel, and the fuel is proved sufficient: every settlement of a started pending run
  decreases `wbound` (Row08Withdraw.lean), and every further round fails a new boundary among the
  `eb j`. No theorem assumes that a loop completed.
-/
import SvelteAsync.ExtError
import SvelteAsync.Row08Withdraw

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full

open SvelteAsync (Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- Expression `j` is destroyed: it is inside a failed boundary (async.error.boundary: the content
  of a failed boundary is destroyed; sec-annex-d-async-row08-fail). -/
def dz (inB : Nat → Nat → Bool) (failed : List Nat) (j : Nat) : Bool := failed.any (fun B => inB B j)

/-- The started pending runs, of batches and held, of destroyed expressions: the work that must be
  withdrawn (sec-createasyncexpression step 3, async.pending.destroyed-work;
  sec-annex-d-async-row08-fail). -/
def dzPending (inB : Nat → Nat → Bool) (failed : List Nat) (st : St V) : List Rid :=
  ((st.bs.map (·.runs)).flatten ++ st.held).filterMap (fun r =>
    if !r.blk && r.out.isNone && dz inB failed r.rid.expr then some r.rid else none)

/-- The outcome with which a withdrawn run is settled in the machine: the committed value of the
  expression, or the default value; it is never shown (sec-annex-d-async-row08-fail). -/
def wval (st : St V) (x : Rid) : V :=
  match st.shown x.expr with
  | some c => c.val
  | none => default

/-- Withdraw the destroyed work, one run at a time, with fuel `n` (sec-createasyncexpression step 3;
  sec-annex-d-async-row08-fail): the state, the withdrawn runs, and whether nothing is left. -/
def withdraw (A : App V) (inB : Nat → Nat → Bool) (failed : List Nat) : Nat → St V → List Rid → St V × List Rid × Bool
  | 0, st, wd => (st, wd, (dzPending inB failed st).isEmpty)
  | n + 1, st, wd =>
    match dzPending inB failed st with
    | [] => (st, wd, true)
    | x :: _ => withdraw A inB failed n (step A st (.resolve x (wval st x))) (wd ++ [x])

/-- The boundaries that handle a committed rejection of an expression that is not destroyed
  (async.error.boundary; the outcome of destroyed work is ignored, async.expr.destroyed;
  sec-annex-d-async-row08-fail). A rejection of content that does not show yet is handled when the
  content is shown (its unit is revealed), as in `ExtError.lean` (sec-annex-d-async-row08-findings). -/
def failNowX (A : App V) (isRej : V → Bool) (eb : Nat → Nat) (inB : Nat → Nat → Bool) (failed : List Nat)
    (st : St V) : List Nat :=
  (List.range A.nA).filterMap (fun j =>
    if dz inB failed j then none
    else match st.shown j with
      | some c => if isRej c.val then some (eb j) else none
      | none => none)

/-- The state (sec-annex-d-async-row08-fail): the machine, the failed boundaries and the withdrawn
  runs. -/
structure ZSt (V : Type) where
  st : St V
  failed : List Nat
  wd : List Rid

/-- The parameters of rejections and destruction (sec-annex-d-async-row08-fail): which outcomes are
  rejections, the boundary that handles the errors of each expression (async.error.boundary), and
  which expressions a boundary destroys when it fails. -/
structure FP (V : Type) where
  isRej : V → Bool
  eb : Nat → Nat
  inB : Nat → Nat → Bool

/-- The failed boundaries after state `st`: the new boundaries that handle a committed rejection
  (async.error.boundary; sec-annex-d-async-row08-fail). -/
def addFail (A : App V) (P : FP V) (failed : List Nat) (st : St V) : List Nat :=
  failed ++ (failNowX A P.isRej P.eb P.inB failed st).filter (fun B => decide (B ∉ failed))

/-- The fuel of a withdrawal (sec-annex-d-async-row08-fail): more than the bound of
  Row08Withdraw.lean, which every settlement of a started pending run decreases. -/
def fuel (A : App V) (st : St V) : Nat := wbound A st + 1

/-- The rounds after an input (async.error.boundary, async.pending.destroyed-work;
  sec-annex-d-async-row08-fail): the boundaries that fail, then the withdrawal of the work they
  destroy; again while the commits of a withdrawal fail a further boundary. -/
def rounds (A : App V) (P : FP V) : Nat → List Nat → St V → List Rid → List Nat × St V × List Rid
  | 0, F, st, wd => (F, st, wd)
  | n + 1, F, st, wd =>
    let F1 := addFail A P F st
    let w := withdraw A P.inB F1 (fuel A st) st []
    if addFail A P F1 w.1 = F1 then (F1, w.1, wd ++ w.2.1)
    else rounds A P n F1 w.1 (wd ++ w.2.1)

/-- After the machine's state `st` (sec-annex-d-async-row08-fail): `A.nA + 1` rounds, enough since
  every round but the last fails a new boundary `eb j`. -/
def post (A : App V) (P : FP V) (f : ZSt V) (st : St V) : ZSt V :=
  let r := rounds A P (A.nA + 1) f.failed st []
  { st := r.2.1, failed := r.1, wd := f.wd ++ r.2.2 }

/-- One input (sec-annex-d-async-row08-fail). -/
def zstep (A : App V) (P : FP V) (f : ZSt V) (e : Event V) : ZSt V := post A P f (step A f.st e)

/-- Mounting (sec-async-initial; sec-annex-d-async-row08-fail). -/
def zinit (A : App V) (P : FP V) : ZSt V := post A P ⟨init A, [], []⟩ (init A)

/-- The reachable states (sec-annex-d-async-row08-fail). -/
inductive ZReach (A : App V) (P : FP V) : ZSt V → Prop where
  | init : ZReach A P (zinit A P)
  | step {f : ZSt V} (e : Event V) : ZReach A P f → ZReach A P (zstep A P f e)

/-! ## Withdrawal -/

theorem withdraw_reach {A : App V} {inB : Nat → Nat → Bool} {failed : List Nat} :
    ∀ (n : Nat) (st : St V) (wd : List Rid), Reach A st → Reach A (withdraw A inB failed n st wd).1
  | 0, st, wd, h => h
  | n + 1, st, wd, h => by
    simp only [withdraw]
    split
    · exact h
    · exact withdraw_reach n _ _ (.step _ h)

theorem withdraw_follows {A : App V} {inB : Nat → Nat → Bool} {failed : List Nat} :
    ∀ (n : Nat) (st : St V) (wd : List Rid), Follows st (withdraw A inB failed n st wd).1
  | 0, st, wd => Follows.refl st
  | n + 1, st, wd => by
    simp only [withdraw]
    split
    · exact Follows.refl st
    · exact (follows_step A _ _).trans (withdraw_follows n _ _)

theorem mem_dzPending {inB : Nat → Nat → Bool} {F : List Nat} {st : St V} {x : Rid}
    (h : x ∈ dzPending inB F st) : pendingRid st x = true ∧ dz inB F x.expr = true := by
  unfold dzPending at h
  obtain ⟨r, hr, hx⟩ := List.mem_filterMap.1 h
  by_cases hc : (!r.blk && r.out.isNone && dz inB F r.rid.expr) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hx
    subst hx
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    refine ⟨?_, hc.2⟩
    unfold pendingRid
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨l, hl, hrl⟩ := List.mem_flatten.1 hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
      exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨b, hb, List.any_eq_true.2 ⟨r, hrl, by simp [hc.1.1, hc.1.2]⟩⟩))
    · exact Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨r, hr, by simp [hc.1.1, hc.1.2]⟩))
  · simp only [Bool.not_eq_true] at hc
    simp [hc] at hx

theorem withdraw_mem {A : App V} {inB : Nat → Nat → Bool} {F : List Nat} :
    ∀ (n : Nat) (st : St V) (wd : List Rid), ∀ x ∈ (withdraw A inB F n st wd).2.1, x ∈ wd ∨ dz inB F x.expr = true
  | 0, st, wd, x, hx => .inl hx
  | n + 1, st, wd, x, hx => by
    simp only [withdraw] at hx
    split at hx
    · exact .inl hx
    · rename_i y ys hz
      rcases withdraw_mem n _ _ x hx with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h
          subst h
          exact .inr (mem_dzPending (hz ▸ List.mem_cons_self ..)).2
      · exact .inr h

/-- **The withdrawal completes** (sec-createasyncexpression step 3, async.pending.destroyed-work;
  sec-annex-d-async-row08-fail): from a reachable state, with fuel above `wbound`, no started pending
  run of a destroyed expression is left. -/
theorem withdraw_complete {A : App V} (hA : A.WF) {inB : Nat → Nat → Bool} {F : List Nat} :
    ∀ (n : Nat) (st : St V) (wd : List Rid), Reach A st → wbound A st < n →
      dzPending inB F (withdraw A inB F n st wd).1 = []
  | 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, st, wd, h, hn => by
    simp only [withdraw]
    split
    · rename_i hz; exact hz
    · rename_i x xs hz
      have hp := (mem_dzPending (hz ▸ List.mem_cons_self ..)).1
      have hlt := wbound_step hA h (wval st x) hp
      exact withdraw_complete hA n _ _ (.step _ h) (by omega)

/-! ## The failed boundaries -/

theorem addFail_mono {A : App V} {P : FP V} {failed : List Nat} {st : St V} {B : Nat} (h : B ∈ failed) :
    B ∈ addFail A P failed st := List.mem_append_left _ h

theorem dz_mono {inB : Nat → Nat → Bool} {F F' : List Nat} (hs : ∀ B ∈ F, B ∈ F') {j : Nat}
    (h : dz inB F j = true) : dz inB F' j = true := by
  obtain ⟨B, hB, hj⟩ := List.any_eq_true.1 h
  exact List.any_eq_true.2 ⟨B, hs B hB, hj⟩

theorem dz_anti {inB : Nat → Nat → Bool} {F F' : List Nat} (hs : ∀ B ∈ F, B ∈ F') {j : Nat}
    (h : dz inB F' j = false) : dz inB F j = false := by
  cases hd : dz inB F j
  · rfl
  · rw [dz_mono hs hd] at h; cases h

theorem mem_failNowX {A : App V} {P : FP V} {F : List Nat} {st : St V} {B : Nat}
    (h : B ∈ failNowX A P.isRej P.eb P.inB F st) :
    ∃ j < A.nA, P.eb j = B ∧ dz P.inB F j = false ∧ ∃ c, st.shown j = some c ∧ P.isRej c.val = true := by
  unfold failNowX at h
  obtain ⟨j, hj, hm⟩ := List.mem_filterMap.1 h
  cases hd : dz P.inB F j
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm
    cases hs : st.shown j with
    | none => rw [hs] at hm; cases hm
    | some c =>
      rw [hs] at hm
      simp only at hm
      split at hm
      · rename_i hr; cases hm; exact ⟨j, List.mem_range.1 hj, rfl, hd, c, hs, hr⟩
      · cases hm
  · simp [hd] at hm

theorem failNowX_of {A : App V} {P : FP V} {F : List Nat} {st : St V} {j : Nat} (hj : j < A.nA)
    (hd : dz P.inB F j = false) {c : Shown V} (hc : st.shown j = some c) (hr : P.isRej c.val = true) :
    P.eb j ∈ failNowX A P.isRej P.eb P.inB F st :=
  List.mem_filterMap.2 ⟨j, List.mem_range.2 hj, by simp [hd, hc, hr]⟩

theorem failNowX_anti {A : App V} {P : FP V} {F F' : List Nat} (hs : ∀ B ∈ F, B ∈ F') {st : St V} {B : Nat}
    (h : B ∈ failNowX A P.isRej P.eb P.inB F' st) : B ∈ failNowX A P.isRej P.eb P.inB F st := by
  obtain ⟨j, hj, rfl, hd, c, hc, hr⟩ := mem_failNowX h
  exact failNowX_of hj (dz_anti hs hd) hc hr

theorem mem_addFail {A : App V} {P : FP V} {F : List Nat} {st : St V} {B : Nat} :
    B ∈ addFail A P F st ↔ B ∈ F ∨ B ∈ failNowX A P.isRej P.eb P.inB F st := by
  unfold addFail
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · by_cases hF : B ∈ F
      · exact .inl hF
      · exact .inr ⟨h, hF⟩

theorem addFail_eq {A : App V} {P : FP V} {F : List Nat} {st : St V}
    (hc : ∀ B ∈ failNowX A P.isRej P.eb P.inB F st, B ∈ F) : addFail A P F st = F := by
  unfold addFail
  have : (failNowX A P.isRej P.eb P.inB F st).filter (fun B => decide (B ∉ F)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro B hB
    have := List.mem_filter.1 hB
    simp only [decide_eq_true_eq] at this
    exact this.2 (hc B this.1)
  rw [this, List.append_nil]

theorem closed_of_eq {A : App V} {P : FP V} {F : List Nat} {st : St V} (he : addFail A P F st = F) :
    ∀ B ∈ failNowX A P.isRej P.eb P.inB F st, B ∈ F := by
  intro B hB
  have := mem_addFail.2 (.inr hB)
  rwa [he] at this

/-- The boundaries `eb j` that have not failed (sec-annex-d-async-row08-fail). -/
def gap (A : App V) (P : FP V) (F : List Nat) : Nat :=
  (((List.range A.nA).map P.eb).filter (fun B => decide (B ∉ F))).length

theorem gap_lt {A : App V} {P : FP V} {F : List Nat} {st : St V} (he : addFail A P F st ≠ F) :
    gap A P (addFail A P F st) < gap A P F := by
  have ⟨B, hB, hBF⟩ : ∃ B ∈ failNowX A P.isRej P.eb P.inB F st, B ∉ F := by
    apply Classical.byContradiction
    intro hn
    exact he (addFail_eq (fun B hB => Classical.byContradiction (fun hBF => hn ⟨B, hB, hBF⟩)))
  obtain ⟨j, hj, rfl, _⟩ := mem_failNowX hB
  unfold gap
  apply filter_len_lt
  · intro C _ hC
    simp only [decide_eq_true_eq] at hC ⊢
    exact fun h => hC (addFail_mono h)
  · exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  · simpa using hBF
  · simpa using mem_addFail.2 (.inr hB)

theorem gap_le (A : App V) (P : FP V) (F : List Nat) : gap A P F ≤ A.nA := by
  unfold gap
  have := List.length_filter_le (fun B => decide (B ∉ F)) ((List.range A.nA).map P.eb)
  simpa using this

/-- What the rounds establish (sec-annex-d-async-row08-fail). -/
structure RoundsPost (A : App V) (P : FP V) (F : List Nat) (st : St V) (wd : List Rid)
    (r : List Nat × St V × List Rid) : Prop where
  reach : Reach A r.2.1
  follows : Follows st r.2.1
  mono : ∀ B ∈ F, B ∈ r.1
  closed : ∀ B ∈ failNowX A P.isRej P.eb P.inB r.1 r.2.1, B ∈ r.1
  nil : dzPending P.inB r.1 r.2.1 = []
  wd : ∀ x ∈ r.2.2, x ∈ wd ∨ dz P.inB r.1 x.expr = true
  cause : ∀ B ∈ r.1, B ∉ F → ∃ s, Reach A s ∧ Follows st s ∧ Follows s r.2.1 ∧
    ∃ j < A.nA, P.eb j = B ∧ dz P.inB F j = false ∧ ∃ c, s.shown j = some c ∧ P.isRej c.val = true

theorem rounds_spec {A : App V} (hA : A.WF) (P : FP V) :
    ∀ (n : Nat) (F : List Nat) (st : St V) (wd : List Rid), Reach A st → gap A P (addFail A P F st) < n →
      RoundsPost A P F st wd (rounds A P n F st wd)
  | 0, _, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, F, st, wd, h, hn => by
    simp only [rounds]
    have hw := withdraw_reach (A := A) (inB := P.inB) (failed := addFail A P F st) (fuel A st) st [] h
    have hwf := withdraw_follows (A := A) (inB := P.inB) (failed := addFail A P F st) (fuel A st) st []
    have hwn := withdraw_complete (inB := P.inB) (F := addFail A P F st) hA (fuel A st) st [] h (Nat.lt_succ_self _)
    have hwm := withdraw_mem (A := A) (inB := P.inB) (F := addFail A P F st) (fuel A st) st []
    -- a boundary added by the first `addFail` is caused in `st`
    have cause1 : ∀ B ∈ addFail A P F st, B ∉ F → ∃ j < A.nA, P.eb j = B ∧ dz P.inB F j = false ∧
        ∃ c, st.shown j = some c ∧ P.isRej c.val = true := by
      intro B hB hBF
      rcases mem_addFail.1 hB with h1 | h1
      · exact absurd h1 hBF
      · exact mem_failNowX h1
    split
    · rename_i he
      exact ⟨hw, hwf, fun B hB => addFail_mono hB, closed_of_eq he, hwn,
        fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · exact .inl hx
          · rcases hwm x hx with h1 | h1
            · cases h1
            · exact .inr h1,
        fun B hB hBF => ⟨st, h, Follows.refl st, hwf, cause1 B hB hBF⟩⟩
    · rename_i he
      have hg := gap_lt he
      have ih := rounds_spec hA P n (addFail A P F st) _
        (wd ++ (withdraw A P.inB (addFail A P F st) (fuel A st) st []).2.1) hw (by omega)
      refine ⟨ih.reach, hwf.trans ih.follows, fun B hB => ih.mono B (addFail_mono hB), ih.closed, ih.nil, ?_, ?_⟩
      · intro x hx
        rcases ih.wd x hx with h1 | h1
        · rcases List.mem_append.1 h1 with h1 | h1
          · exact .inl h1
          · rcases hwm x h1 with h2 | h2
            · cases h2
            · exact .inr (dz_mono ih.mono h2)
        · exact .inr h1
      · intro B hB hBF
        by_cases hB1 : B ∈ addFail A P F st
        · exact ⟨st, h, Follows.refl st, hwf.trans ih.follows, cause1 B hB1 hBF⟩
        · obtain ⟨s, hs, hf1, hf2, j, hj, hjB, hd, c, hc, hr⟩ := ih.cause B hB hB1
          exact ⟨s, hs, hwf.trans hf1, hf2, j, hj, hjB, dz_anti (fun C hC => addFail_mono hC) hd, c, hc, hr⟩

theorem post_spec {A : App V} (hA : A.WF) (P : FP V) (f : ZSt V) {st : St V} (h : Reach A st) :
    RoundsPost A P f.failed st [] (rounds A P (A.nA + 1) f.failed st []) :=
  rounds_spec hA P _ _ _ _ h (Nat.lt_succ_of_le (gap_le A P _))

/-! ## The invariants of the reachable states -/

/-- The invariants of the reachable states (sec-annex-d-async-row08-fail): the machine's state is
  reachable; the failed boundaries include every boundary that handles a committed rejection of an
  expression that is not destroyed; no started pending run of a destroyed expression is left; and
  every withdrawn run is of a destroyed expression. -/
structure ZInv (A : App V) (P : FP V) (f : ZSt V) : Prop where
  reach : Reach A f.st
  closed : ∀ B ∈ failNowX A P.isRej P.eb P.inB f.failed f.st, B ∈ f.failed
  nil : dzPending P.inB f.failed f.st = []
  wd : ∀ x ∈ f.wd, dz P.inB f.failed x.expr = true

theorem post_inv {A : App V} (hA : A.WF) (P : FP V) (f : ZSt V) (hwd : ∀ x ∈ f.wd, dz P.inB f.failed x.expr = true)
    {st : St V} (h : Reach A st) : ZInv A P (post A P f st) := by
  have R := post_spec hA P f h
  refine ⟨R.reach, R.closed, R.nil, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact dz_mono R.mono (hwd x hx)
  · rcases R.wd x hx with h1 | h1
    · cases h1
    · exact h1

/-- **The invariant of the reachable states** (sec-annex-d-async-row08-fail). -/
theorem zreach_inv {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) : ZInv A P f := by
  induction h with
  | init => exact post_inv hA P _ (fun x hx => by cases hx) .init
  | step e _ ih => exact post_inv hA P _ ih.wd (.step e ih.reach)

theorem zreach_reach {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) : Reach A f.st :=
  (zreach_inv hA h).reach

theorem zstep_failed_mono {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (e : Event V) :
    ∀ B ∈ f.failed, B ∈ (zstep A P f e).failed :=
  (post_spec hA P f (.step e (zreach_reach hA h))).mono

/-! ## Theorems -/

/-- **A committed rejection fails its boundary** (async.error.boundary; sec-annex-d-async-row08-fail):
  in every reachable state, the boundary that handles an expression that is not destroyed and whose
  committed outcome is a rejection is failed. -/
theorem row08_fail_commit {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f)
    {j : Nat} (hj : j < A.nA) (hd : dz P.inB f.failed j = false) {c : Shown V} (hc : f.st.shown j = some c)
    (hr : P.isRej c.val = true) : P.eb j ∈ f.failed :=
  (zreach_inv hA h).closed _ (failNowX_of hj hd hc hr)

/-- **A boundary fails only for a rejection that the input commits** (async.error.boundary,
  async.batch.wait, async.expr.destroyed; sec-annex-d-async-row08-fail): in every reachable state,
  a boundary that an input fails handles an expression `j` that was not destroyed before the input,
  whose committed outcome, in a reachable state of the machine between the state before the input
  and the state after it, is a rejection; before the input the committed outcome of `j` was not a
  rejection, and the input commits a batch or reveals a unit before that state. A rejection of
  destroyed or obsolete work, or one committed before, fails no boundary. -/
theorem row08_fail_cause {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (e : Event V)
    {B : Nat} (hB : B ∉ f.failed) (hB' : B ∈ (zstep A P f e).failed) :
    ∃ j < A.nA, P.eb j = B ∧ dz P.inB f.failed j = false ∧
      (∀ c, f.st.shown j = some c → P.isRej c.val = false) ∧
      ∃ s, Reach A s ∧ Follows s (zstep A P f e).st ∧ (∃ c, s.shown j = some c ∧ P.isRej c.val = true) ∧
        ∃ ext, s.log = f.st.log ++ ext ∧ ((∃ ids, Ev.commit ids ∈ ext) ∨ ∃ U, Ev.reveal U ∈ ext) := by
  have I := zreach_inv hA h
  have R := post_spec hA P f (.step e I.reach)
  obtain ⟨s, hs, hf1, hf2, j, hj, hjB, hd, c, hc, hr⟩ := R.cause B hB' hB
  have hnot : ∀ c', f.st.shown j = some c' → P.isRej c'.val = false := by
    intro c' hc'
    cases hr' : P.isRej c'.val
    · rfl
    · exact absurd (I.closed _ (hjB ▸ failNowX_of hj hd hc' hr')) hB
  have hf := (follows_step A f.st e).trans hf1
  obtain ⟨⟨ext, hl, hw⟩, _⟩ := hf
  refine ⟨j, hj, hjB, hd, hnot, s, hs, hf2, ⟨c, hc, hr⟩, ext, hl, ?_⟩
  apply Classical.byContradiction
  intro hn
  have hsh := (hw (fun ids hi => hn (.inl ⟨ids, hi⟩)) (fun U hi => hn (.inr ⟨U, hi⟩))).2.1
  rw [hsh] at hc
  have := hnot c hc
  rw [hr] at this; cases this

/-- **Destroyed work is withdrawn** (async.pending.destroyed-work, sec-createasyncexpression step 3;
  sec-annex-d-async-row08-fail): in every reachable state, no batch and no content that does not show
  yet has a started pending run of an expression inside a failed boundary. -/
theorem row08_fail_withdrawn {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) :
    (∀ b ∈ f.st.bs, ∀ r ∈ b.runs, r.blk = false → r.out = none → dz P.inB f.failed r.rid.expr = false) ∧
    (∀ r ∈ f.st.held, r.blk = false → r.out = none → dz P.inB f.failed r.rid.expr = false) := by
  have hz := (zreach_inv hA h).nil
  have key : ∀ r ∈ (f.st.bs.map (·.runs)).flatten ++ f.st.held, r.blk = false → r.out = none →
      dz P.inB f.failed r.rid.expr = false := by
    intro r hr hb ho
    have := List.filterMap_eq_nil_iff.1 hz r hr
    cases hd : dz P.inB f.failed r.rid.expr
    · rfl
    · simp [hb, ho, hd] at this
  refine ⟨fun b hb r hr => key r (List.mem_append_left _ (List.mem_flatten.2 ⟨b.runs, List.mem_map.2 ⟨b, hb, rfl⟩, hr⟩)),
    fun r hr => key r (List.mem_append_right _ hr)⟩

/-- `$effect.pending()` counted without destroyed work (async.pending.destroyed-work;
  sec-annex-d-async-row08-fail). -/
def pendingLive (A : App V) (P : FP V) (f : ZSt V) (B : Nat) : Nat :=
  let p := fun (r : Run V) => !r.blk && r.out.isNone && decide (A.nb r.rid.expr = B) && !dz P.inB f.failed r.rid.expr
  (f.st.bs.map (fun b => (b.runs.filter p).length)).sum + (f.st.held.filter p).length

/-- **Withdrawn work stops counting for `$effect.pending()`** (async.pending.destroyed-work,
  async.effect-pending.count; sec-annex-d-async-row08-fail): in every reachable state, the count of
  the machine counts no work inside a failed boundary. -/
theorem row08_fail_pending_live {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (B : Nat) :
    pendingIn A f.st B = pendingLive A P f B := by
  obtain ⟨hb, hh⟩ := row08_fail_withdrawn hA h
  unfold pendingIn pendingLive
  have hf : ∀ (rs : List (Run V)), (∀ r ∈ rs, r.blk = false → r.out = none → dz P.inB f.failed r.rid.expr = false) →
      rs.filter (fun r => !r.blk && r.out.isNone && decide (A.nb r.rid.expr = B)) =
        rs.filter (fun r => !r.blk && r.out.isNone && decide (A.nb r.rid.expr = B) && !dz P.inB f.failed r.rid.expr) := by
    intro rs hrs
    apply List.filter_congr
    intro r hr
    cases hbl : r.blk
    · cases ho : r.out
      · simp [hrs r hr hbl ho]
      · simp
    · simp
  simp only
  rw [hf f.st.held hh]
  congr 1
  congr 1
  apply List.map_congr_left
  intro b hbm
  rw [hf b.runs (hb b hbm)]

/-- **A batch waits only for work that is not destroyed** (async.pending.destroyed-work,
  async.batch.commit; sec-annex-d-async-row08-fail): in every reachable state, every open batch has a
  started pending run of an expression that is not inside a failed boundary: a batch whose only
  pending work was inside a failed boundary has been committed or merged. -/
theorem row08_fail_waits_live {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) :
    ∀ b ∈ f.st.bs, ∃ r ∈ b.runs, r.out = none ∧ r.blk = false ∧ dz P.inB f.failed r.rid.expr = false := by
  have hr := zreach_reach hA h
  have hw := (row08_fail_withdrawn hA h).1
  intro b hb
  obtain ⟨r0, hr0, ho0⟩ := full_pending_or_committed hA hr b hb
  -- a pending run of `b` leads, through the runs it waits for, to a started pending run
  have key : ∀ n, ∀ r ∈ b.runs, r.rid.expr ≤ n → r.out = none → ∃ r' ∈ b.runs, r'.out = none ∧ r'.blk = false := by
    intro n
    induction n with
    | zero =>
      intro r hr' hle ho
      cases hbl : r.blk
      · exact ⟨r, hr', ho, hbl⟩
      · obtain ⟨k, hk, _, _⟩ := full_blocked_waits hA hr b hb r hr' hbl
        omega
    | succ n ih =>
      intro r hr' hle ho
      cases hbl : r.blk
      · exact ⟨r, hr', ho, hbl⟩
      · obtain ⟨k, hk, _, r', hr'', ho'⟩ := full_blocked_waits hA hr b hb r hr' hbl
        have hm := ownRun_mem hr''
        exact ih r' hm.1 (by rw [hm.2]; omega) ho'
  obtain ⟨r', hr', ho', hb'⟩ := key r0.rid.expr r0 hr0 (Nat.le_refl _) ho0
  exact ⟨r', hr', ho', hb', hw b hb r' hr' hb' ho'⟩

/-- **The outcome of withdrawn or obsolete work is ignored** (async.expr.destroyed,
  async.abort.discard-outcome; sec-annex-d-async-row08-fail): in every reachable state, the
  settlement of a run that is not a started pending run, in particular of a run that was withdrawn,
  with any outcome (for example a rejection), changes neither the machine nor the failed boundaries,
  and withdraws nothing. -/
theorem row08_fail_obsolete {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (x : Rid) (v : V)
    (hp : pendingRid f.st x = false) : zstep A P f (.resolve x v) = f := by
  have I := zreach_inv hA h
  have hs := full_obsolete_ignored hA I.reach x v hp
  have he : addFail A P f.failed f.st = f.failed := addFail_eq I.closed
  have hwd : ∀ n, withdraw A P.inB f.failed n f.st [] = (f.st, [], true) := by
    intro n; cases n <;> simp [withdraw, I.nil]
  simp only [zstep, post, hs, rounds, he, hwd, ↓reduceIte, List.append_nil]

/-! ## What is shown -/

/-- The value of expression `j` shown in the DOM (sec-annex-d-async-row08-fail): its committed value,
  if its unit shows its content and it is not inside a failed boundary, which shows its `failed`
  snippet instead (async.error.boundary). -/
def shownX (A : App V) (P : FP V) (f : ZSt V) (j : Nat) : Option V :=
  if dz P.inB f.failed j || !(decide (A.pb j ∈ f.st.rev)) then none else (f.st.shown j).map (·.val)

/-- The parameters respect the scope of the content (sec-annex-d-async-row08-fail): an expression
  that can read the async signal of an expression destroyed by `B` is itself destroyed by `B`. The
  content of a boundary is a template, whose await expressions no expression reads, and the
  components inside it, whose async deriveds are read only by expressions of the same component
  and of the content it encloses (sec-async-derived-runtime), all of it inside `B`. -/
def FP.Scoped (A : App V) (P : FP V) : Prop :=
  ∀ j B, (A.req j).Reads (fun key => ∀ k, key = .asy k → P.inB B k = true → P.inB B j = true)

/-- **What is shown comes from the real world, never from a withdrawal** (async.batch.atomic,
  async.error.boundary, async.expr.destroyed; sec-annex-d-async-row08-fail): in every reachable
  state, an expression inside a failed boundary shows nothing; one that is not and whose unit shows
  its content shows its committed value, computed by a request that read the real world; that
  value is not the outcome of a withdrawn run; and, when the parameters respect the scope of the
  content, every async value it read is the committed value of an expression that is not destroyed,
  which is not the outcome of a withdrawn run either. -/
theorem row08_fail_shown {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (j : Nat) (hj : j < A.nA) :
    (dz P.inB f.failed j = true → shownX A P f j = none) ∧
    (dz P.inB f.failed j = false → A.pb j ∈ f.st.rev → ∃ c, shownX A P f j = some c.val ∧ f.st.shown j = some c ∧
      (∀ q ∈ c.deps, K A f.st q.1 = q.2) ∧ c.req = (A.req j).eval (K A f.st) ∧ c.rid ∉ f.wd ∧
      (P.Scoped A → ∀ k u, (Key.asy k, u) ∈ c.deps → dz P.inB f.failed k = false ∧
        ∃ c', f.st.shown k = some c' ∧ c'.val = u ∧ c'.rid ∉ f.wd)) := by
  have I := zreach_inv hA h
  have hB := (reach_inv hA I.reach).base
  -- a committed value of an expression that is not destroyed is not the outcome of a withdrawn run
  have nwd : ∀ k c, dz P.inB f.failed k = false → f.st.shown k = some c → c.rid ∉ f.wd := by
    intro k c hd hc hm
    have := I.wd _ hm
    rw [(hB.shownWF k c hc).2.1, hd] at this
    cases this
  refine ⟨fun hd => by simp [shownX, hd], fun hd hr => ?_⟩
  obtain ⟨c, hc, hdeps, _, hreq⟩ := (full_no_torn_reads hA I.reach).2 j hj hr
  refine ⟨c, by simp [shownX, hd, hr, hc], hc, hdeps, hreq, nwd j c hd hc, fun hS k u hku => ?_⟩
  -- the expression read `k`, so `k` is destroyed by no failed boundary
  obtain ⟨_, _, po, hrun⟩ := hB.shownWF j c hc
  have hdk : dz P.inB f.failed k = false := by
    cases hdk : dz P.inB f.failed k
    · rfl
    · obtain ⟨B, hBf, hBk⟩ := List.any_eq_true.1 hdk
      have := KProg.run_reads (hS j B) hrun (.asy k, u) hku k rfl hBk
      have : dz P.inB f.failed j = true := List.any_eq_true.2 ⟨B, hBf, this⟩
      rw [hd] at this; cases this
  refine ⟨hdk, ?_⟩
  have hK := hdeps _ hku
  simp only [K] at hK
  cases hck : f.st.shown k with
  | none =>
    -- the unit of `k` encloses the unit of `j`, so it shows its content and `k` is committed
    have hk := KProg.run_reads (hA.reads j) hrun (.asy k, u) hku k rfl
    have hrk : A.pb k ∈ f.st.rev := anc_in_rev hB.revTop hk.2 hr
    obtain ⟨c2, hc2, _⟩ := (full_no_torn_reads hA I.reach).2 k (by omega) hrk
    rw [hck] at hc2; cases hc2
  | some c' => rw [hck] at hK; exact ⟨c', rfl, hK, nwd k c' hdk hck⟩

/-! ## The DOM with the `failed` snippets -/

/-- A token of the DOM with failed boundaries (async.error.boundary; sec-annex-d-async-row08-fail): a
  token of the machine's DOM, or the `failed` snippet of boundary `B` in place of its content. -/
inductive ZTok (V : Type) where
  | d (t : DTok V)
  | failed (b : Nat)
  deriving DecidableEq, Repr

/-- The template rendered as `renderT`, where a failed boundary (`fl`) shows its `failed` snippet in
  place of its content, which is skipped, whether or not it shows its `pending` snippet
  (async.error.boundary, sec-createboundarycontent; sec-annex-d-async-row08-fail). -/
def renderZ (snip fl : Nat → Bool) (ko : Key → V) (aval : Nat → Option V) (revd : Nat → Bool) :
    List (Tok V) → Nat → List (ZTok V)
  | [], _ => []
  | t :: ts, d + 1 =>
    match t with
    | .openE _ | .openB _ => renderZ snip fl ko aval revd ts (d + 2)
    | .closeE | .closeB => renderZ snip fl ko aval revd ts d
    | _ => renderZ snip fl ko aval revd ts (d + 1)
  | t :: ts, 0 =>
    match t with
    | .tag p => .d (.val (some (p.eval ko))) :: renderZ snip fl ko aval revd ts 0
    | .aexp j => .d (.val (aval j)) :: renderZ snip fl ko aval revd ts 0
    | .openE n => .d (.openE n) :: renderZ snip fl ko aval revd ts 0
    | .closeE => .d .closeE :: renderZ snip fl ko aval revd ts 0
    | .openB B =>
      if fl B then .failed B :: renderZ snip fl ko aval revd ts 1
      else if snip B && !revd B then .d (.pend B) :: renderZ snip fl ko aval revd ts 1
      else renderZ snip fl ko aval revd ts 0
    | .closeB => renderZ snip fl ko aval revd ts 0

/-- The DOM of the client with the failed boundaries (async.error.boundary, async.initial.root-waits;
  sec-annex-d-async-row08-fail): nothing until the root content is shown, then the template rendered
  with the real world, every failed boundary showing its `failed` snippet. -/
def domZ (A : App V) (f : ZSt V) : Option (List (ZTok V)) :=
  if 0 ∈ f.st.rev then
    some (renderZ A.snip (fun B => decide (B ∈ f.failed)) (K A f.st) (fun j => (f.st.shown j).map (·.val))
      (fun B => decide (B ∈ f.st.rev)) A.tmpl 0)
  else none

theorem renderZ_nofail (snip : Nat → Bool) (ko : Key → V) (aval : Nat → Option V) (revd : Nat → Bool) :
    ∀ (ts : List (Tok V)) (d : Nat), renderZ snip (fun _ => false) ko aval revd ts d =
      (renderT snip ko aval revd ts d).map ZTok.d
  | [], _ => rfl
  | t :: ts, d + 1 => by
    cases t <;> simp only [renderZ, renderT] <;> exact renderZ_nofail snip ko aval revd ts _
  | t :: ts, 0 => by
    cases t with
    | openB B =>
      simp only [renderZ, renderT, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [renderZ_nofail snip ko aval revd ts]
    | _ => simp [renderZ, renderT, renderZ_nofail snip ko aval revd ts]

/-- **Without a failed boundary, the DOM is the machine's** (async.error.boundary;
  sec-annex-d-async-row08-fail): in a state in which no boundary has failed, `domZ` is the DOM of the
  extended machine, token for token. -/
theorem row08_fail_dom_nofail (A : App V) (f : ZSt V) (hf : f.failed = []) :
    domZ A f = (dom A f.st).map (·.map ZTok.d) := by
  unfold domZ dom
  have : (fun B => decide (B ∈ f.failed)) = fun _ => false := by funext B; simp [hf]
  rw [this]
  split <;> simp [renderZ_nofail]

end SvelteAsync.Full.Row08
