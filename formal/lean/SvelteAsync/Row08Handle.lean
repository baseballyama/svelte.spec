/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-handle): how a
  boundary handles the error it takes (sec-boundaryhandleerrornow, sec-boundaryfail), connected to
  the machine with failed boundaries whose parameters come from the template (Row08Nest.lean).

  Row08Nest.lean decides which boundary fails and which content it destroys, and shows the place of
  its `failed` snippet; whether a boundary handles errors is a boolean `hnd`. Here:
  * the properties `onerror` and `failed` of every boundary are ECMAScript values, a parameter
    with the oracle `BJ` of ECMAScript (ToBoolean, whether a value is undefined or null, and
    IsCallable); a boundary is able to handle errors when one of them is truthy (`able`,
    svelte-boundary.able), and `hnd` is `able`;
  * every boundary that fails takes an error, the rejection that makes it fail: the rounds of
    Row08Fail.lean are run again with the errors recorded (`roundsE`), and they are the rounds of
    the machine (`roundsE_proj`); the state of the machine at the start of every round of every
    input of the run is kept (`HSt.tr`, a history of the run that the runtime does not observe), and
    every error is the committed rejection of an expression in one of those states;
  * after the input (the boundary task runs before the flush returns, sec-boundaryhandleerrornow
    step 3), the runtime performs, for each boundary that failed in the input, in order:
    BoundaryHandleErrorNow step 1 (the content is removed, `remove B`), step 3.a (nothing more if
    the boundary has been destroyed: a boundary that failed in the same input encloses it), the
    transformation of the error (`tf`, the `transformError` option, a parameter that completes
    normally), BoundaryFail step 4 when `onerror` is not undefined or null: a call of `onerror` with
    the value when it is callable (`onerror B v`), otherwise the TypeError that the call throws
    (ECMA-262 Call, step 2) is passed by step 4.b to the innermost boundary able to handle errors
    that encloses the parent of `B` (`throwOn B T`, the root `0` when there is none), and the
    `failed` snippet is not rendered (svelte-boundary.onerror-throws); otherwise step 6 (the
    `failed` snippet rendered with the value when `failed` is truthy, `render B v`); an error that
    no boundary handles is thrown out of the flush (`uncaught v`, async.error.no-boundary). What the
    boundary `T` then does with the TypeError is not modelled: after a `throwOn`, as after an
    `uncaught`, the model no longer follows the specification (sec-annex-d-async-row08c-not-proved).

  The machine itself is unchanged: the state is a reachable state of the machine with failed
  boundaries (`hreach_zreach`), and every theorem of Row08Fail.lean and Row08Nest.lean applies.
-/
import SvelteAsync.Row08Nest

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full

open SvelteAsync (Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The ECMAScript values of the properties of a boundary -/

/-- The oracle of ECMAScript for the properties of a boundary (sec-svelte-boundary-client,
  sec-boundaryfail; sec-annex-d-core-javascript): `truthy` is ToBoolean (ECMA-262, ToBoolean),
  `nullish` whether a value is undefined or null, and `callable` IsCallable (ECMA-262, IsCallable;
  Call throws a TypeError when it is false). -/
structure BJ (R : Type) where
  truthy : R → Bool
  nullish : R → Bool
  callable : R → Bool

/-- The laws of the oracle that the proofs use (ECMA-262, ToBoolean: undefined and null are
  falsy, and a callable value is an object, which is truthy; sec-annex-d-async-row08-handle). -/
def BJ.Lawful {R : Type} (J : BJ R) : Prop :=
  (∀ x, J.nullish x = true → J.truthy x = false) ∧ (∀ x, J.callable x = true → J.truthy x = true)

/-- The parameters of the model (sec-boundaryhandleerrornow, sec-boundaryfail,
  sec-annex-d-async-row08-handle): which outcomes are rejections, the parents of the boundaries,
  the oracle, the values of the properties `onerror` and `failed` of each boundary (they do not
  change), and `transformError` (sec-ssr; the identity when the option is not given). -/
structure HP (V R : Type) where
  isRej : V → Bool
  bpar : Nat → Nat
  J : BJ R
  onerror : Nat → R
  failed : Nat → R
  tf : V → V

/-- A boundary is able to handle errors when ToBoolean of its `onerror` or of its `failed`
  property is true (svelte-boundary.able, sec-svelte-boundary-client). -/
def HP.able {R : Type} (H : HP V R) (B : Nat) : Bool := H.J.truthy (H.onerror B) || H.J.truthy (H.failed B)

/-- The parameters of the machine with failed boundaries (Row08Nest.lean) for these properties:
  the innermost enclosing boundary that is able to handle errors takes them (svelte-boundary.able,
  svelte-boundary.nested; sec-annex-d-async-row08-handle). -/
def HP.fp {R : Type} (A : App V) (H : HP V R) : FP V := nestFP A H.isRej H.bpar H.able

/-! ## The errors that the failing boundaries take -/

/-- The rejection that boundary `B` takes in state `st` with the failed boundaries `F`: that of
  the first expression it handles that is not destroyed and whose committed outcome is a
  rejection (async.error.boundary, sec-boundaryhandleerror; sec-annex-d-async-row08-handle). -/
def errOf (A : App V) (P : FP V) (F : List Nat) (st : St V) (B : Nat) : Option V :=
  (List.range A.nA).findSome? (fun j =>
    if dz P.inB F j then none
    else if P.eb j = B then
      match st.shown j with
      | some c => if P.isRej c.val then some c.val else none
      | none => none
    else none)

/-- The list without repetitions, in the order of first occurrence
  (sec-annex-d-async-row08-handle). -/
def uniq : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (uniq xs).filter (fun y => y != x)

/-- The boundaries that fail in state `st` and the error each takes (sec-boundaryhandleerror,
  async.error.boundary; sec-annex-d-async-row08-handle). -/
def newErrs (A : App V) (P : FP V) (F : List Nat) (st : St V) : List (Nat × V) :=
  (uniq ((failNowX A P.isRej P.eb P.inB F st).filter (fun B => decide (B ∉ F)))).filterMap
    (fun B => (errOf A P F st B).map (fun v => (B, v)))

/-- The result of the rounds with errors (sec-annex-d-async-row08-handle): the failed boundaries,
  the state, the withdrawn runs, the errors taken, and the failed boundaries and the state at the
  start of every round. -/
structure RE (V : Type) where
  F : List Nat
  st : St V
  wd : List Rid
  es : List (Nat × V)
  tr : List (List Nat × St V)

/-- The rounds of Row08Fail.lean with the errors that the failing boundaries take and the states
  in which the rounds start (sec-annex-d-async-row08-handle). -/
def roundsE (A : App V) (P : FP V) :
    Nat → List Nat → St V → List Rid → List (Nat × V) → List (List Nat × St V) → RE V
  | 0, F, st, wd, es, tr => ⟨F, st, wd, es, tr⟩
  | n + 1, F, st, wd, es, tr =>
    let F1 := addFail A P F st
    let w := withdraw A P.inB F1 (fuel A st) st []
    let es1 := es ++ newErrs A P F st
    let tr1 := tr ++ [(F, st)]
    if addFail A P F1 w.1 = F1 then ⟨F1, w.1, wd ++ w.2.1, es1, tr1⟩
    else roundsE A P n F1 w.1 (wd ++ w.2.1) es1 tr1

/-- `post` with the errors taken and the states of the rounds (sec-annex-d-async-row08-handle). -/
def postE (A : App V) (P : FP V) (f : ZSt V) (st : St V) : ZSt V × List (Nat × V) × List (List Nat × St V) :=
  let r := roundsE A P (A.nA + 1) f.failed st [] [] []
  ({ st := r.st, failed := r.F, wd := f.wd ++ r.wd }, r.es, r.tr)

/-! ## The runtime: the boundary tasks -/

/-- An observable action of the runtime (sec-boundaryhandleerrornow, sec-boundaryfail,
  sec-annex-d-async-row08-handle): the content of `B` is removed (step 1 of
  BoundaryHandleErrorNow), `onerror` of `B` is called with `v` (step 4.a of BoundaryFail), the
  call of the `onerror` of `B` throws a TypeError because it is not callable and step 4.b passes it
  to the boundary `T` (the root `0` when no boundary is able to handle it), the `failed` snippet of
  `B` is rendered with `v` (step 6.a), and an error `v` that no boundary handles is thrown out of
  the flush (async.error.no-boundary). -/
inductive HEv (V : Type) where
  | remove (B : Nat)
  | onerror (B : Nat) (v : V)
  | throwOn (B : Nat) (T : Nat)
  | render (B : Nat) (v : V)
  | uncaught (v : V)
  deriving DecidableEq, Repr

/-- BoundaryFail(`B`, `v`, `failed`) for a boundary that has not been destroyed
  (sec-boundaryfail steps 3 to 7, svelte-boundary.onerror, svelte-boundary.onerror-throws,
  svelte-boundary.failed; sec-annex-d-async-row08-handle): when `onerror` is not undefined or null,
  it is called (step 4.a); when it is not callable, the call throws a TypeError (ECMA-262, Call
  step 2), which step 4.b passes to InvokeErrorBoundary from the parent of `B`, that is to the
  innermost enclosing boundary able to handle errors (`heb`, the root when none is), and nothing
  more is done for `B` (either the error propagates, or the boundary that takes it destroys `B`,
  step 5); otherwise the `failed` snippet is rendered when `failed` is truthy (step 6). -/
def bfail {R : Type} (H : HP V R) (B : Nat) (v : V) : List (HEv V) :=
  if H.J.nullish (H.onerror B) then (if H.J.truthy (H.failed B) then [.render B v] else [])
  else if H.J.callable (H.onerror B) then .onerror B v :: (if H.J.truthy (H.failed B) then [.render B v] else [])
  else [.throwOn B (heb H.bpar H.able (H.bpar B))]

/-- The task of one error (sec-boundaryhandleerrornow step 3, sec-boundaryfail;
  async.error.no-boundary): an error of the root is thrown out of the flush; a boundary that a
  boundary failed in the same input encloses has been destroyed and does nothing (step 3.a);
  otherwise BoundaryFail with the transformed error (steps 3.b to 3.e). -/
def chunk {R : Type} (H : HP V R) (F : List Nat) (p : Nat × V) : List (HEv V) :=
  if p.1 = 0 then [.uncaught p.2]
  else if hidB H.bpar F (H.bpar p.1) then []
  else bfail H p.1 (H.tf p.2)

/-- The boundary tasks of the errors `es`, run after the flush, with the failed boundaries `F` at
  that time (sec-boundaryhandleerrornow step 3, sec-boundaryfail; async.error.no-boundary). -/
def tasks {R : Type} (H : HP V R) (F : List Nat) (es : List (Nat × V)) : List (HEv V) :=
  es.flatMap (chunk H F)

/-- Step 1 of BoundaryHandleErrorNow for the errors `es`: the content of every failing boundary is
  removed (svelte-boundary.remove-content; sec-annex-d-async-row08-handle). -/
def removes (es : List (Nat × V)) : List (HEv V) :=
  (es.filter (fun p => p.1 != 0)).map (fun p => .remove p.1)

/-- The state (sec-annex-d-async-row08-handle): the machine with failed boundaries, the log of the
  actions of the runtime, and the history of the run: the failed boundaries and the state of the
  machine at the start of every round of every input, in order (not observed by the runtime). -/
structure HSt (V : Type) where
  z : ZSt V
  log : List (HEv V)
  tr : List (List Nat × St V)

/-- After the machine's state (sec-annex-d-async-row08-handle). -/
def hfinish {R : Type} (H : HP V R) (h : HSt V) (p : ZSt V × List (Nat × V) × List (List Nat × St V)) : HSt V :=
  { z := p.1, log := h.log ++ removes p.2.1 ++ tasks H p.1.failed p.2.1, tr := h.tr ++ p.2.2 }

/-- One input (sec-annex-d-async-row08-handle). -/
def hstep {R : Type} (A : App V) (H : HP V R) (h : HSt V) (e : Event V) : HSt V :=
  hfinish H h (postE A (H.fp A) h.z (step A h.z.st e))

/-- Mounting (sec-async-initial; sec-annex-d-async-row08-handle). -/
def hinit {R : Type} (A : App V) (H : HP V R) : HSt V :=
  hfinish H ⟨⟨init A, [], []⟩, [], []⟩ (postE A (H.fp A) ⟨init A, [], []⟩ (init A))

/-- The reachable states (sec-annex-d-async-row08-handle). -/
inductive HReach {R : Type} (A : App V) (H : HP V R) : HSt V → Prop where
  | init : HReach A H (hinit A H)
  | step {h : HSt V} (e : Event V) : HReach A H h → HReach A H (hstep A H h e)

/-! ## The rounds with errors are the rounds of the machine -/

theorem roundsE_proj (A : App V) (P : FP V) :
    ∀ (n : Nat) (F : List Nat) (st : St V) (wd : List Rid) (es : List (Nat × V)) (tr : List (List Nat × St V)),
      ((roundsE A P n F st wd es tr).F, (roundsE A P n F st wd es tr).st, (roundsE A P n F st wd es tr).wd) =
        rounds A P n F st wd
  | 0, _, _, _, _, _ => rfl
  | n + 1, F, st, wd, es, tr => by
    simp only [roundsE, rounds]
    by_cases hc : addFail A P (addFail A P F st) (withdraw A P.inB (addFail A P F st) (fuel A st) st []).1 =
        addFail A P F st
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact roundsE_proj A P n _ _ _ _ _

theorem postE_fst (A : App V) (P : FP V) (f : ZSt V) (st : St V) : (postE A P f st).1 = post A P f st := by
  have := roundsE_proj A P (A.nA + 1) f.failed st [] [] []
  simp only [postE, post]
  rw [← this]

/-! ## Lemmas on the errors taken -/

theorem mem_uniq : ∀ {l : List Nat} {x : Nat}, x ∈ uniq l ↔ x ∈ l
  | [], _ => by simp [uniq]
  | y :: ys, x => by
    simp only [uniq, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
    rw [mem_uniq]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact .inl h
      · by_cases hx : x = y
        · exact .inl hx
        · exact .inr ⟨h, hx⟩

theorem nodup_uniq : ∀ (l : List Nat), (uniq l).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    simp only [uniq]
    refine List.nodup_cons.2 ⟨?_, (nodup_uniq ys).filter _⟩
    intro h
    simp at h

theorem errOf_spec {A : App V} {P : FP V} {F : List Nat} {st : St V} {B : Nat} {v : V}
    (h : errOf A P F st B = some v) :
    ∃ j < A.nA, P.eb j = B ∧ dz P.inB F j = false ∧ ∃ c, st.shown j = some c ∧ P.isRej c.val = true ∧ c.val = v := by
  obtain ⟨j, hj, hf⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨j, List.mem_range.1 hj, ?_⟩
  cases hd : dz P.inB F j
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hf
    by_cases he : P.eb j = B
    · rw [ite_eq_left he] at hf
      cases hs : st.shown j with
      | none => rw [hs] at hf; cases hf
      | some c =>
        rw [hs] at hf
        simp only at hf
        by_cases hr : P.isRej c.val = true
        · rw [ite_eq_left hr] at hf
          cases hf
          exact ⟨he, rfl, c, rfl, hr, rfl⟩
        · rw [ite_eq_right hr] at hf; cases hf
    · rw [ite_eq_right he] at hf; cases hf
  · simp [hd] at hf

theorem errOf_isSome {A : App V} {P : FP V} {F : List Nat} {st : St V} {B : Nat}
    (h : B ∈ failNowX A P.isRej P.eb P.inB F st) : (errOf A P F st B).isSome = true := by
  obtain ⟨j, hj, he, hd, c, hc, hr⟩ := mem_failNowX h
  cases hn : errOf A P F st B
  · exfalso
    have := List.findSome?_eq_none_iff.1 hn j (List.mem_range.2 hj)
    simp [hd, he, hc, hr] at this
  · rfl

theorem map_fst_filterMap (g : Nat → Option V) :
    ∀ (l : List Nat), (∀ x ∈ l, (g x).isSome = true) →
      (l.filterMap (fun B => (g B).map (fun v => (B, v)))).map Prod.fst = l
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h x (List.mem_cons_self ..))
    simp only [List.filterMap_cons, hv, Option.map_some, List.map_cons]
    rw [map_fst_filterMap g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- What the errors of one state establish (sec-annex-d-async-row08-handle). -/
theorem newErrs_spec {A : App V} {P : FP V} {F : List Nat} {st : St V} :
    (∀ p ∈ newErrs A P F st, p.1 ∉ F ∧ p.1 ∈ addFail A P F st ∧
      ∃ j < A.nA, P.eb j = p.1 ∧ dz P.inB F j = false ∧ ∃ c, st.shown j = some c ∧ P.isRej c.val = true ∧ c.val = p.2) ∧
    (∀ B ∈ addFail A P F st, B ∉ F → B ∈ (newErrs A P F st).map Prod.fst) ∧
    ((newErrs A P F st).map Prod.fst).Nodup := by
  have hmap : (newErrs A P F st).map Prod.fst = uniq ((failNowX A P.isRej P.eb P.inB F st).filter (fun B => decide (B ∉ F))) := by
    unfold newErrs
    exact map_fst_filterMap _ _ (fun B hB => errOf_isSome (List.mem_filter.1 (mem_uniq.1 hB)).1)
  refine ⟨?_, ?_, by rw [hmap]; exact nodup_uniq _⟩
  · intro p hp
    unfold newErrs at hp
    obtain ⟨B, hB, hpB⟩ := List.mem_filterMap.1 hp
    have hB' := List.mem_filter.1 (mem_uniq.1 hB)
    cases hv : errOf A P F st B with
    | none => rw [hv] at hpB; cases hpB
    | some v =>
      rw [hv] at hpB
      cases hpB
      have hnf : B ∉ F := by simpa using hB'.2
      exact ⟨hnf, mem_addFail.2 (.inr hB'.1), errOf_spec hv⟩
  · intro B hB hBF
    rw [hmap, mem_uniq, List.mem_filter]
    rcases mem_addFail.1 hB with h | h
    · exact absurd h hBF
    · exact ⟨h, by simpa using hBF⟩

/-- What the errors and the history of the rounds establish (sec-annex-d-async-row08-handle): the
  boundaries that fail in the rounds are exactly those of the errors, each once, and each takes the
  rejection of an expression it handles, committed in the state at the start of one of the rounds
  and not destroyed by the boundaries failed then; those states are reachable states of the
  machine, in the order of the rounds, between the state before the rounds and the state after. -/
structure ErrPost (A : App V) (P : FP V) (F : List Nat) (st : St V) (Fe : List Nat) (ste : St V)
    (E : List (Nat × V)) (T : List (List Nat × St V)) : Prop where
  mem : ∀ p ∈ E, p.1 ∉ F ∧ p.1 ∈ Fe ∧ ∃ q ∈ T,
    ∃ j < A.nA, P.eb j = p.1 ∧ dz P.inB q.1 j = false ∧ ∃ c, q.2.shown j = some c ∧ P.isRej c.val = true ∧ c.val = p.2
  trace : ∀ q ∈ T, Reach A q.2 ∧ Follows st q.2 ∧ Follows q.2 ste
  run : T.Pairwise (fun a b => Follows a.2 b.2)
  follows : Follows st ste
  complete : ∀ B ∈ Fe, B ∉ F → B ∈ E.map Prod.fst
  nodup : (E.map Prod.fst).Nodup

theorem roundsE_spec {A : App V} (hA : A.WF) (P : FP V) :
    ∀ (n : Nat) (F : List Nat) (st : St V) (wd : List Rid) (es : List (Nat × V)) (tr : List (List Nat × St V)),
      Reach A st → gap A P (addFail A P F st) < n →
      ∃ E T, (roundsE A P n F st wd es tr).es = es ++ E ∧ (roundsE A P n F st wd es tr).tr = tr ++ T ∧
        ErrPost A P F st (roundsE A P n F st wd es tr).F (roundsE A P n F st wd es tr).st E T
  | 0, _, _, _, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, F, st, wd, es, tr, h, hn => by
    have hw := withdraw_reach (A := A) (inB := P.inB) (failed := addFail A P F st) (fuel A st) st [] h
    have hwf := withdraw_follows (A := A) (inB := P.inB) (failed := addFail A P F st) (fuel A st) st []
    obtain ⟨m1, c1, n1⟩ := newErrs_spec (A := A) (P := P) (F := F) (st := st)
    simp only [roundsE]
    by_cases hc : addFail A P (addFail A P F st) (withdraw A P.inB (addFail A P F st) (fuel A st) st []).1 =
        addFail A P F st
    · rw [ite_eq_left hc]
      refine ⟨newErrs A P F st, [(F, st)], rfl, rfl, ⟨fun p hp => ?_, ?_, List.pairwise_singleton _ _, hwf, c1, n1⟩⟩
      · obtain ⟨h1, h2, j, hj, he, hd, c, hcs, hr, hv⟩ := m1 p hp
        exact ⟨h1, h2, (F, st), List.mem_singleton_self _, j, hj, he, hd, c, hcs, hr, hv⟩
      · intro q hq
        rw [List.mem_singleton] at hq
        subst hq
        exact ⟨h, Follows.refl st, hwf⟩
    · rw [ite_eq_right hc]
      have hg := gap_lt hc
      obtain ⟨E2, T2, hE2, hT2, P2⟩ := roundsE_spec hA P n (addFail A P F st) _ (wd ++ (withdraw A P.inB (addFail A P F st)
        (fuel A st) st []).2.1) (es ++ newErrs A P F st) (tr ++ [(F, st)]) hw (by omega)
      have R := rounds_spec hA P n (addFail A P F st) _ (wd ++ (withdraw A P.inB (addFail A P F st)
        (fuel A st) st []).2.1) hw (by omega)
      rw [← roundsE_proj A P n _ _ _ (es ++ newErrs A P F st) (tr ++ [(F, st)])] at R
      refine ⟨newErrs A P F st ++ E2, (F, st) :: T2, by rw [hE2, List.append_assoc], by rw [hT2]; simp,
        ⟨?_, ?_, ?_, hwf.trans R.follows, ?_, ?_⟩⟩
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨h1, h2, j, hj, he, hd, c, hcs, hr, hv⟩ := m1 p hp
          exact ⟨h1, R.mono _ h2, (F, st), List.mem_cons_self .., j, hj, he, hd, c, hcs, hr, hv⟩
        · obtain ⟨h1, h2, q, hq, rest⟩ := P2.mem p hp
          exact ⟨fun h => h1 (addFail_mono h), h2, q, List.mem_cons_of_mem _ hq, rest⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨h, Follows.refl _, hwf.trans R.follows⟩
        · obtain ⟨t1, t2, t3⟩ := P2.trace q hq
          exact ⟨t1, hwf.trans t2, t3⟩
      · exact List.pairwise_cons.2 ⟨fun q hq => hwf.trans (P2.trace q hq).2.1, P2.run⟩
      · intro B hB hBF
        rw [List.map_append, List.mem_append]
        by_cases h1 : B ∈ addFail A P F st
        · exact .inl (c1 B h1 hBF)
        · exact .inr (P2.complete B hB h1)
      · rw [List.map_append, List.nodup_append]
        refine ⟨n1, P2.nodup, ?_⟩
        intro a ha b hb hab
        subst hab
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hb
        exact (P2.mem q hq).1 (hqp ▸ (m1 p hp).2.1)

theorem postE_spec {A : App V} (hA : A.WF) (P : FP V) (f : ZSt V) {st : St V} (h : Reach A st) :
    ErrPost A P f.failed st (postE A P f st).1.failed (postE A P f st).1.st (postE A P f st).2.1 (postE A P f st).2.2 := by
  obtain ⟨E, T, hE, hT, hP⟩ := roundsE_spec hA P (A.nA + 1) f.failed st [] [] [] h (Nat.lt_succ_of_le (gap_le A P _))
  simp only [List.nil_append] at hE hT
  simp only [postE]
  rw [hE, hT]
  exact hP

/-! ## Lemmas on lists -/

/-- `a` comes before `b` in `l` (sec-annex-d-async-row08-handle). -/
def Before {α : Type} (l : List α) (a b : α) : Prop := ∃ l1 l2 l3, l = l1 ++ a :: (l2 ++ b :: l3)

theorem Before.append_right {α : Type} {l : List α} {a b : α} (h : Before l a b) (m : List α) : Before (l ++ m) a b := by
  obtain ⟨l1, l2, l3, rfl⟩ := h
  exact ⟨l1, l2, l3 ++ m, by simp⟩

theorem Before.append_left {α : Type} {l : List α} {a b : α} (m : List α) (h : Before l a b) : Before (m ++ l) a b := by
  obtain ⟨l1, l2, l3, rfl⟩ := h
  exact ⟨m ++ l1, l2, l3, by simp⟩

theorem before_of_mem {α : Type} {l m : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ m) : Before (l ++ m) a b := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  obtain ⟨m1, m2, rfl⟩ := List.append_of_mem hb
  exact ⟨l1, l2 ++ m1, m2, by simp⟩

theorem nodup_filterMap_unique {α : Type} {g : α → Option Nat} :
    ∀ {l : List α}, (l.filterMap g).Nodup → ∀ {a b : α} {x : Nat}, a ∈ l → b ∈ l → g a = some x → g b = some x → a = b
  | [], _, _, _, _, ha, _, _, _ => by cases ha
  | c :: l, hn, a, b, x, ha, hb, hga, hgb => by
    rw [List.filterMap_cons] at hn
    have key : ∀ d ∈ l, g c = some x → g d = some x → False := by
      intro d hd hc hd'
      rw [hc] at hn
      exact (List.nodup_cons.1 hn).1 (List.mem_filterMap.2 ⟨d, hd, hd'⟩)
    have hn' : (l.filterMap g).Nodup := by
      cases hc : g c with
      | none => rw [hc] at hn; exact hn
      | some y => rw [hc] at hn; exact (List.nodup_cons.1 hn).2
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (key b hb' hga hgb).elim
    · exact (key a ha' hgb hga).elim
    · exact nodup_filterMap_unique hn' ha' hb' hga hgb

theorem hidB_mono {bpar : Nat → Nat} {F F' : List Nat} (hs : ∀ B ∈ F, B ∈ F') {C : Nat}
    (h : hidB bpar F' C = false) : hidB bpar F C = false := by
  cases hc : hidB bpar F C
  · rfl
  · obtain ⟨B, hB, hb⟩ := List.any_eq_true.1 hc
    have : hidB bpar F' C = true := List.any_eq_true.2 ⟨B, hs B hB, hb⟩
    rw [this] at h; cases h

/-! ## The actions of one boundary task -/

/-- The boundary of a call of `onerror` (sec-boundaryfail step 4; sec-annex-d-async-row08-handle). -/
def onB : HEv V → Option Nat
  | .onerror B _ => some B
  | _ => none

/-- The boundary of a call of `onerror` that throws because it is not callable (sec-boundaryfail
  step 4; sec-annex-d-async-row08-handle). -/
def thB : HEv V → Option Nat
  | .throwOn B _ => some B
  | _ => none

/-- The boundary of a rendering of the `failed` snippet (sec-boundaryfail step 6;
  sec-annex-d-async-row08-handle). -/
def rdB : HEv V → Option Nat
  | .render B _ => some B
  | _ => none

/-- The boundary of a removal of content (sec-boundaryhandleerrornow step 1;
  sec-annex-d-async-row08-handle). -/
def rmB : HEv V → Option Nat
  | .remove B => some B
  | _ => none

/-- The root `0` for an error thrown out of the flush (async.error.no-boundary;
  sec-annex-d-async-row08-handle). -/
def ucB : HEv V → Option Nat
  | .uncaught _ => some 0
  | _ => none

theorem tasks_eq {R : Type} (H : HP V R) (F : List Nat) (es : List (Nat × V)) :
    tasks H F es = es.flatMap (chunk H F) := rfl

theorem chunk_kind {R : Type} (H : HP V R) (F : List Nat) (p : Nat × V) (g : HEv V → Option Nat)
    (hg : g = onB ∨ g = rdB ∨ g = ucB ∨ g = thB) :
    (chunk H F p).filterMap g = [] ∨ (chunk H F p).filterMap g = [p.1] := by
  unfold chunk bfail
  by_cases h0 : p.1 = 0
  · simp only [h0, ↓reduceIte]
    rcases hg with rfl | rfl | rfl | rfl <;> simp [onB, rdB, ucB, thB]
  · simp only [h0, ↓reduceIte]
    by_cases hh : hidB H.bpar F (H.bpar p.1) = true
    · simp [hh]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]
      rcases hg with rfl | rfl | rfl | rfl <;>
        cases H.J.nullish (H.onerror p.1) <;> cases H.J.callable (H.onerror p.1) <;>
          cases H.J.truthy (H.failed p.1) <;> simp [List.filterMap_cons, onB, rdB, ucB, thB]

theorem flatMap_kind_sub {R : Type} (H : HP V R) (F : List Nat) (g : HEv V → Option Nat)
    (hg : g = onB ∨ g = rdB ∨ g = ucB ∨ g = thB) : ∀ (E : List (Nat × V)),
      ((E.flatMap (chunk H F)).filterMap g).Sublist (E.map Prod.fst)
  | [] => by simp
  | p :: E => by
    rw [List.flatMap_cons, List.filterMap_append, List.map_cons]
    rcases chunk_kind H F p g hg with h | h <;> rw [h]
    · exact (flatMap_kind_sub H F g hg E).cons _
    · exact (flatMap_kind_sub H F g hg E).cons_cons _

theorem removes_rmB (E : List (Nat × V)) : ((removes E).filterMap rmB).Sublist (E.map Prod.fst) := by
  unfold removes
  rw [List.filterMap_map]
  have : (List.filter (fun p => p.1 != 0) E).filterMap (rmB ∘ fun p => HEv.remove (V := V) p.1) =
      (E.filter (fun p => p.1 != 0)).map Prod.fst := by
    rw [← List.filterMap_eq_map]; rfl
  rw [this]
  exact (List.filter_sublist (l := E)).map _

theorem removes_other (E : List (Nat × V)) (g : HEv V → Option Nat) (hg : g = onB ∨ g = rdB ∨ g = ucB ∨ g = thB) :
    (removes E).filterMap g = [] := by
  unfold removes
  rw [List.filterMap_map]
  apply List.filterMap_eq_nil_iff.2
  intro p _
  rcases hg with rfl | rfl | rfl | rfl <;> rfl

/-- The actions of one task (sec-boundaryhandleerrornow step 3, sec-boundaryfail;
  sec-annex-d-async-row08-handle). -/
theorem mem_chunk {R : Type} {H : HP V R} {F : List Nat} {p : Nat × V} {e : HEv V} :
    e ∈ chunk H F p ↔ (p.1 = 0 ∧ e = .uncaught p.2) ∨ (p.1 ≠ 0 ∧ hidB H.bpar F (H.bpar p.1) = false ∧ (
      (H.J.nullish (H.onerror p.1) = false ∧ H.J.callable (H.onerror p.1) = true ∧ e = .onerror p.1 (H.tf p.2)) ∨
      (H.J.nullish (H.onerror p.1) = false ∧ H.J.callable (H.onerror p.1) = false ∧
        e = .throwOn p.1 (heb H.bpar H.able (H.bpar p.1))) ∨
      ((H.J.nullish (H.onerror p.1) = true ∨ H.J.callable (H.onerror p.1) = true) ∧ H.J.truthy (H.failed p.1) = true ∧
        e = .render p.1 (H.tf p.2)))) := by
  unfold chunk bfail
  by_cases h0 : p.1 = 0
  · simp [h0]
  · by_cases hh : hidB H.bpar F (H.bpar p.1) = true
    · simp [h0, hh]
    · cases hn : H.J.nullish (H.onerror p.1) <;> cases hc : H.J.callable (H.onerror p.1) <;>
        cases ht : H.J.truthy (H.failed p.1) <;> simp_all

theorem tasks_rmB {R : Type} (H : HP V R) (F : List Nat) (E : List (Nat × V)) : (tasks H F E).filterMap rmB = [] := by
  rw [tasks_eq]
  apply List.filterMap_eq_nil_iff.2
  intro e he
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.1 he
  rcases mem_chunk.1 hp with ⟨_, rfl⟩ | ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> rfl

theorem mem_tasks {R : Type} {H : HP V R} {F : List Nat} {E : List (Nat × V)} {e : HEv V} (he : e ∈ tasks H F E) :
    ∃ p ∈ E, e ∈ chunk H F p := List.mem_flatMap.1 he

theorem mem_chunk_onerror {R : Type} {H : HP V R} {F : List Nat} {p : Nat × V} {B : Nat} {v : V}
    (h : HEv.onerror B v ∈ chunk H F p) :
    p.1 = B ∧ B ≠ 0 ∧ hidB H.bpar F (H.bpar B) = false ∧ H.J.nullish (H.onerror B) = false ∧
      H.J.callable (H.onerror B) = true ∧ v = H.tf p.2 := by
  rcases mem_chunk.1 h with ⟨_, he⟩ | ⟨h0, hh, ⟨hn, hc, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩⟩ <;> cases he
  exact ⟨rfl, h0, hh, hn, hc, rfl⟩

theorem mem_chunk_throw {R : Type} {H : HP V R} {F : List Nat} {p : Nat × V} {B T : Nat}
    (h : HEv.throwOn B T ∈ chunk H F p) :
    p.1 = B ∧ B ≠ 0 ∧ hidB H.bpar F (H.bpar B) = false ∧ H.J.nullish (H.onerror B) = false ∧
      H.J.callable (H.onerror B) = false ∧ T = heb H.bpar H.able (H.bpar B) := by
  rcases mem_chunk.1 h with ⟨_, he⟩ | ⟨h0, hh, ⟨_, _, he⟩ | ⟨hn, hc, he⟩ | ⟨_, _, he⟩⟩ <;> cases he
  exact ⟨rfl, h0, hh, hn, hc, rfl⟩

theorem mem_chunk_render {R : Type} {H : HP V R} {F : List Nat} {p : Nat × V} {B : Nat} {v : V}
    (h : HEv.render B v ∈ chunk H F p) :
    p.1 = B ∧ B ≠ 0 ∧ hidB H.bpar F (H.bpar B) = false ∧ H.J.truthy (H.failed B) = true ∧ v = H.tf p.2 ∧
      (H.J.nullish (H.onerror B) = true ∨ H.J.callable (H.onerror B) = true) ∧
      (H.J.nullish (H.onerror B) = false → Before (chunk H F p) (.onerror B v) (.render B v)) := by
  rcases mem_chunk.1 h with ⟨_, he⟩ | ⟨h0, hh, ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨hnc, ht, he⟩⟩ <;> cases he
  refine ⟨rfl, h0, hh, ht, rfl, hnc, fun hn => ?_⟩
  have hc : H.J.callable (H.onerror p.1) = true := by rcases hnc with h' | h' <;> simp_all
  have : chunk H F p = [.onerror p.1 (H.tf p.2), .render p.1 (H.tf p.2)] := by
    simp [chunk, bfail, h0, hh, hn, hc, ht]
  rw [this]
  exact ⟨[], [], [], rfl⟩

theorem mem_chunk_uncaught {R : Type} {H : HP V R} {F : List Nat} {p : Nat × V} {v : V}
    (h : HEv.uncaught v ∈ chunk H F p) : p.1 = 0 ∧ v = p.2 := by
  rcases mem_chunk.1 h with ⟨h0, he⟩ | ⟨_, _, ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩⟩ <;> cases he
  exact ⟨h0, rfl⟩

theorem mem_removes {E : List (Nat × V)} {B : Nat} : HEv.remove B ∈ removes E ↔ B ≠ 0 ∧ B ∈ E.map Prod.fst := by
  unfold removes
  simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq, HEv.remove.injEq]
  constructor
  · rintro ⟨p, ⟨hp, h0⟩, rfl⟩; exact ⟨h0, p, hp, rfl⟩
  · rintro ⟨h0, p, hp, rfl⟩; exact ⟨p, ⟨hp, h0⟩, rfl⟩

theorem removes_kind {E : List (Nat × V)} {e : HEv V} (he : e ∈ removes E) : ∃ B, e = .remove B := by
  unfold removes at he
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
  exact ⟨_, rfl⟩

/-! ## The invariant of the reachable states -/

section Inv

variable {R : Type} (A : App V) (H : HP V R)

/-- The committed rejection of expression `j` in a state of the history `tr`, at the start of a
  round, when `j` was not destroyed by the boundaries failed then, whose value transformed by `g`
  is `v` (async.error.boundary, async.expr.destroyed; sec-annex-d-async-row08-handle). -/
def RejIn (tr : List (List Nat × St V)) (j : Nat) (g : V → V) (v : V) : Prop :=
  ∃ q ∈ tr, dz (H.fp A).inB q.1 j = false ∧ ∃ c, q.2.shown j = some c ∧ H.isRej c.val = true ∧ v = g c.val

/-- The invariant of the log, for the current state `cur` of the machine, its failed boundaries
  `F` and the history `tr` of the run (sec-annex-d-async-row08-handle). -/
structure HLog (cur : St V) (F : List Nat) (tr : List (List Nat × St V)) (log : List (HEv V)) : Prop where
  trace : ∀ q ∈ tr, Reach A q.2 ∧ Follows q.2 cur
  run : tr.Pairwise (fun a b => Follows a.2 b.2)
  failedOf : ∀ e ∈ log, ∀ B, (onB e = some B ∨ rdB e = some B ∨ rmB e = some B ∨ ucB e = some B ∨ thB e = some B) →
    B ∈ F
  onerror : ∀ B v, HEv.onerror B v ∈ log → B ≠ 0 ∧ H.J.nullish (H.onerror B) = false ∧
    H.J.callable (H.onerror B) = true ∧ ∃ j < A.nA, heb H.bpar H.able (A.nb j) = B ∧ RejIn A H tr j H.tf v
  throwOn : ∀ B T, HEv.throwOn B T ∈ log → B ≠ 0 ∧ H.J.nullish (H.onerror B) = false ∧
    H.J.callable (H.onerror B) = false ∧ T = heb H.bpar H.able (H.bpar B)
  render : ∀ B v, HEv.render B v ∈ log → B ≠ 0 ∧ H.J.truthy (H.failed B) = true ∧
    (H.J.nullish (H.onerror B) = true ∨ H.J.callable (H.onerror B) = true) ∧
    ∃ j < A.nA, heb H.bpar H.able (A.nb j) = B ∧ RejIn A H tr j H.tf v
  uncaught : ∀ v, HEv.uncaught v ∈ log → ∃ j < A.nA, heb H.bpar H.able (A.nb j) = 0 ∧ RejIn A H tr j id v
  complete : ∀ B ∈ F, (B = 0 → ∃ v, HEv.uncaught v ∈ log) ∧ (B ≠ 0 → HEv.remove B ∈ log ∧
    (hidB H.bpar F (H.bpar B) = false →
      (H.J.nullish (H.onerror B) = false → H.J.callable (H.onerror B) = true → ∃ v, HEv.onerror B v ∈ log) ∧
      (H.J.nullish (H.onerror B) = false → H.J.callable (H.onerror B) = false → ∃ T, HEv.throwOn B T ∈ log) ∧
      (H.J.truthy (H.failed B) = true → (H.J.nullish (H.onerror B) = true ∨ H.J.callable (H.onerror B) = true) →
        ∃ v, HEv.render B v ∈ log)))
  nodup : (log.filterMap onB).Nodup ∧ (log.filterMap rdB).Nodup ∧ (log.filterMap rmB).Nodup ∧
    (log.filterMap ucB).Nodup ∧ (log.filterMap thB).Nodup
  order : ∀ B v, (HEv.onerror B v ∈ log → Before log (.remove B) (.onerror B v)) ∧
    (HEv.render B v ∈ log → Before log (.remove B) (.render B v) ∧
      (H.J.nullish (H.onerror B) = false → Before log (.onerror B v) (.render B v)))

theorem rejIn_mono {tr tr' : List (List Nat × St V)} (hs : ∀ q ∈ tr, q ∈ tr') {j : Nat} {g : V → V} {v : V}
    (h : RejIn A H tr j g v) : RejIn A H tr' j g v := by
  obtain ⟨q, hq, rest⟩ := h
  exact ⟨q, hs q hq, rest⟩

/-- The facts about the errors of an input that the preservation uses
  (sec-annex-d-async-row08-handle). -/
theorem hfinish_inv {cur st0 : St V} {F : List Nat} {tr : List (List Nat × St V)} {log : List (HEv V)} {z' : ZSt V}
    {E : List (Nat × V)} {T : List (List Nat × St V)}
    (I : HLog A H cur F tr log) (hcur : Follows cur st0) (hmono : ∀ B ∈ F, B ∈ z'.failed)
    (hE : ErrPost A (H.fp A) F st0 z'.failed z'.st E T)
    (hsub : ∀ B ∈ z'.failed, B ∉ F → B ∈ E.map Prod.fst) :
    HLog A H z'.st z'.failed (tr ++ T) (log ++ removes E ++ tasks H z'.failed E) := by
  -- the boundaries of the errors are new
  have hnew : ∀ p ∈ E, p.1 ∉ F := fun p hp => (hE.mem p hp).1
  have htr : ∀ q ∈ tr, q ∈ tr ++ T := fun q hq => List.mem_append_left _ hq
  have hcause : ∀ p ∈ E, ∃ j < A.nA, heb H.bpar H.able (A.nb j) = p.1 ∧ ∃ q ∈ tr ++ T,
      dz (H.fp A).inB q.1 j = false ∧ ∃ c, q.2.shown j = some c ∧ H.isRej c.val = true ∧ c.val = p.2 := by
    intro p hp
    obtain ⟨_, _, q, hq, j, hj, he, hd, c, hc, hr, hv⟩ := hE.mem p hp
    exact ⟨j, hj, he, q, List.mem_append_right _ hq, hd, c, hc, hr, hv⟩
  have hinF : ∀ p ∈ E, p.1 ∈ z'.failed := fun p hp => (hE.mem p hp).2.1
  -- old events are of old boundaries
  have hold : ∀ e ∈ log, ∀ B, (onB e = some B ∨ rdB e = some B ∨ rmB e = some B ∨ ucB e = some B ∨ thB e = some B) →
      B ∉ E.map Prod.fst := by
    intro e he B hB hBE
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hBE
    exact hnew p hp (I.failedOf e he _ hB)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- trace
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨t1, t2⟩ := I.trace q hq
      exact ⟨t1, t2.trans (hcur.trans hE.follows)⟩
    · exact ⟨(hE.trace q hq).1, (hE.trace q hq).2.2⟩
  · -- run
    refine List.pairwise_append.2 ⟨I.run, hE.run, fun a ha b hb => ?_⟩
    exact (I.trace a ha).2.trans (hcur.trans (hE.trace b hb).2.1)
  · -- failedOf
    intro e he B hB
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact hmono B (I.failedOf e he B hB)
      · obtain ⟨C, rfl⟩ := removes_kind he
        have := (mem_removes.1 he).2
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
        rcases hB with hB | hB | hB | hB | hB <;> simp [onB, rdB, rmB, ucB, thB] at hB
        subst hB; exact hinF p hp
    · obtain ⟨p, hp, hc⟩ := mem_tasks he
      cases e with
      | remove C =>
        have := List.filterMap_eq_nil_iff.1 (tasks_rmB H z'.failed E) _ he
        simp [rmB] at this
      | onerror C v =>
        simp [onB, rdB, rmB, ucB, thB] at hB
        subst hB; obtain ⟨h1, _⟩ := mem_chunk_onerror hc; exact h1 ▸ hinF p hp
      | throwOn C T' =>
        simp [onB, rdB, rmB, ucB, thB] at hB
        subst hB; obtain ⟨h1, _⟩ := mem_chunk_throw hc; exact h1 ▸ hinF p hp
      | render C v =>
        simp [onB, rdB, rmB, ucB, thB] at hB
        subst hB; obtain ⟨h1, _⟩ := mem_chunk_render hc; exact h1 ▸ hinF p hp
      | uncaught v =>
        simp [onB, rdB, rmB, ucB, thB] at hB
        subst hB; obtain ⟨h1, _⟩ := mem_chunk_uncaught hc; exact h1 ▸ hinF p hp
  · -- onerror
    intro B v hv
    rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨a1, a2, a3, j, hj, he, hrj⟩ := I.onerror B v hv
        exact ⟨a1, a2, a3, j, hj, he, rejIn_mono A H htr hrj⟩
      · obtain ⟨C, hC⟩ := removes_kind hv; cases hC
    · obtain ⟨p, hp, hc⟩ := mem_tasks hv
      obtain ⟨h1, h0, _, hn, hcl, rfl⟩ := mem_chunk_onerror hc
      obtain ⟨j, hj, he, q, hq, hd, c, hcs, hr, hv'⟩ := hcause p hp
      exact ⟨h0, hn, hcl, j, hj, h1 ▸ he, q, hq, hd, c, hcs, hr, by rw [hv']⟩
  · -- throwOn
    intro B T' hv
    rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv
      · exact I.throwOn B T' hv
      · obtain ⟨C, hC⟩ := removes_kind hv; cases hC
    · obtain ⟨p, _, hc⟩ := mem_tasks hv
      obtain ⟨_, h0, _, hn, hcl, hT⟩ := mem_chunk_throw hc
      exact ⟨h0, hn, hcl, hT⟩
  · -- render
    intro B v hv
    rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨a1, a2, a3, j, hj, he, hrj⟩ := I.render B v hv
        exact ⟨a1, a2, a3, j, hj, he, rejIn_mono A H htr hrj⟩
      · obtain ⟨C, hC⟩ := removes_kind hv; cases hC
    · obtain ⟨p, hp, hc⟩ := mem_tasks hv
      obtain ⟨h1, h0, _, ht, rfl, hnc, _⟩ := mem_chunk_render hc
      obtain ⟨j, hj, he, q, hq, hd, c, hcs, hr, hv'⟩ := hcause p hp
      exact ⟨h0, ht, hnc, j, hj, h1 ▸ he, q, hq, hd, c, hcs, hr, by rw [hv']⟩
  · -- uncaught
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨j, hj, he, hrj⟩ := I.uncaught v hv
        exact ⟨j, hj, he, rejIn_mono A H htr hrj⟩
      · obtain ⟨C, hC⟩ := removes_kind hv; cases hC
    · obtain ⟨p, hp, hc⟩ := mem_tasks hv
      obtain ⟨h1, rfl⟩ := mem_chunk_uncaught hc
      obtain ⟨j, hj, he, q, hq, hd, c, hcs, hr, hv'⟩ := hcause p hp
      exact ⟨j, hj, h1 ▸ he, q, hq, hd, c, hcs, hr, hv'.symm⟩
  · -- complete
    intro B hB
    have hL : ∀ e ∈ log, e ∈ log ++ removes E ++ tasks H z'.failed E :=
      fun e he => List.mem_append_left _ (List.mem_append_left _ he)
    by_cases hBo : B ∈ F
    · obtain ⟨c0, c1⟩ := I.complete B hBo
      refine ⟨fun h0 => (c0 h0).imp (fun _ h => hL _ h), fun h0 => ?_⟩
      obtain ⟨r, hr⟩ := c1 h0
      refine ⟨hL _ r, fun hh => ?_⟩
      obtain ⟨o1, o2, o3⟩ := hr (hidB_mono hmono hh)
      exact ⟨fun hn hc => (o1 hn hc).imp (fun _ h => hL _ h), fun hn hc => (o2 hn hc).imp (fun _ h => hL _ h),
        fun ht hc => (o3 ht hc).imp (fun _ h => hL _ h)⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hsub B hB hBo)
      have hcm : ∀ e ∈ chunk H z'.failed p, e ∈ log ++ removes E ++ tasks H z'.failed E := by
        intro e he
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, he⟩)
      refine ⟨fun h0 => ⟨p.2, hcm _ (mem_chunk.2 (.inl ⟨h0, rfl⟩))⟩, fun h0 => ⟨?_, fun hh => ⟨fun hn hc => ?_, fun hn hc => ?_,
        fun ht hc => ?_⟩⟩⟩
      · exact List.mem_append_left _ (List.mem_append_right _ (mem_removes.2 ⟨h0, List.mem_map.2 ⟨p, hp, rfl⟩⟩))
      · exact ⟨H.tf p.2, hcm _ (mem_chunk.2 (.inr ⟨h0, hh, .inl ⟨hn, hc, rfl⟩⟩))⟩
      · exact ⟨_, hcm _ (mem_chunk.2 (.inr ⟨h0, hh, .inr (.inl ⟨hn, hc, rfl⟩)⟩))⟩
      · exact ⟨H.tf p.2, hcm _ (mem_chunk.2 (.inr ⟨h0, hh, .inr (.inr ⟨hc, ht, rfl⟩)⟩))⟩
  · -- nodup
    have hE := hE.nodup
    have disj : ∀ (g : HEv V → Option Nat), (g = onB ∨ g = rdB ∨ g = ucB ∨ g = rmB ∨ g = thB) →
        ∀ (l : List Nat), l.Sublist (E.map Prod.fst) → (log.filterMap g).Nodup → (log.filterMap g ++ l).Nodup := by
      intro g hg l hl hn
      refine List.nodup_append.2 ⟨hn, hE.sublist hl, ?_⟩
      intro a ha b hb hab
      subst hab
      obtain ⟨e, he, hge⟩ := List.mem_filterMap.1 ha
      exact hold e he a (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp_all) (hl.subset hb)
    obtain ⟨n1, n2, n3, n4, n5⟩ := I.nodup
    simp only [List.filterMap_append]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [removes_other E onB (.inl rfl), List.append_nil, tasks_eq]
      exact disj onB (.inl rfl) _ (flatMap_kind_sub H _ onB (.inl rfl) E) n1
    · rw [removes_other E rdB (.inr (.inl rfl)), List.append_nil, tasks_eq]
      exact disj rdB (.inr (.inl rfl)) _ (flatMap_kind_sub H _ rdB (.inr (.inl rfl)) E) n2
    · rw [tasks_rmB, List.append_nil]
      exact disj rmB (.inr (.inr (.inr (.inl rfl)))) _ (removes_rmB E) n3
    · rw [removes_other E ucB (.inr (.inr (.inl rfl))), List.append_nil, tasks_eq]
      exact disj ucB (.inr (.inr (.inl rfl))) _ (flatMap_kind_sub H _ ucB (.inr (.inr (.inl rfl))) E) n4
    · rw [removes_other E thB (.inr (.inr (.inr rfl))), List.append_nil, tasks_eq]
      exact disj thB (.inr (.inr (.inr (.inr rfl)))) _ (flatMap_kind_sub H _ thB (.inr (.inr (.inr rfl))) E) n5
  · -- order
    intro B v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · rcases List.mem_append.1 hv with hv | hv
      · rcases List.mem_append.1 hv with hv | hv
        · exact ((I.order B v).1 hv).append_right _ |>.append_right _
        · obtain ⟨C, hC⟩ := removes_kind hv; cases hC
      · obtain ⟨p, hp, hc⟩ := mem_tasks hv
        obtain ⟨h1, h0, _⟩ := mem_chunk_onerror hc
        rw [List.append_assoc]
        refine Before.append_left _ (before_of_mem (mem_removes.2 ⟨h0, List.mem_map.2 ⟨p, hp, h1⟩⟩) hv)
    · rcases List.mem_append.1 hv with hv | hv
      · rcases List.mem_append.1 hv with hv | hv
        · obtain ⟨o1, o2⟩ := (I.order B v).2 hv
          exact ⟨(o1.append_right _).append_right _, fun hn => ((o2 hn).append_right _).append_right _⟩
        · obtain ⟨C, hC⟩ := removes_kind hv; cases hC
      · obtain ⟨p, hp, hc⟩ := mem_tasks hv
        obtain ⟨h1, h0, _, _, _, _, hb⟩ := mem_chunk_render hc
        rw [List.append_assoc]
        refine ⟨Before.append_left _ (before_of_mem (mem_removes.2 ⟨h0, List.mem_map.2 ⟨p, hp, h1⟩⟩) hv), fun hn => ?_⟩
        obtain ⟨E1, E2, rfl⟩ := List.append_of_mem hp
        rw [tasks_eq, List.flatMap_append, List.flatMap_cons]
        exact Before.append_left _ (Before.append_left _ (Before.append_left _ ((hb hn).append_right _)))

end Inv

/-- The invariant of the reachable states (sec-annex-d-async-row08-handle). -/
structure HInv {R : Type} (A : App V) (H : HP V R) (h : HSt V) : Prop where
  zr : ZReach A (H.fp A) h.z
  log : HLog A H h.z.st h.z.failed h.tr h.log

theorem hlog_nil {R : Type} (A : App V) (H : HP V R) (cur : St V) : HLog A H cur [] [] [] where
  trace := fun _ h => by simp at h
  run := List.Pairwise.nil
  failedOf := fun _ h => by simp at h
  onerror := fun _ _ h => by simp at h
  throwOn := fun _ _ h => by simp at h
  render := fun _ _ h => by simp at h
  uncaught := fun _ h => by simp at h
  complete := fun _ h => by simp at h
  nodup := ⟨List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  order := fun _ _ => ⟨fun h => by simp at h, fun h => by simp at h⟩

theorem hstep_z {R : Type} (A : App V) (H : HP V R) (h : HSt V) (e : Event V) :
    (hstep A H h e).z = zstep A (H.fp A) h.z e := by
  simp only [hstep, hfinish, zstep, postE_fst]

theorem hinit_z {R : Type} (A : App V) (H : HP V R) : (hinit A H).z = zinit A (H.fp A) := by
  simp only [hinit, hfinish, zinit, postE_fst]

theorem hreach_zreach {R : Type} {A : App V} {H : HP V R} {h : HSt V} (hr : HReach A H h) :
    ZReach A (H.fp A) h.z := by
  induction hr with
  | init => rw [hinit_z]; exact .init
  | step e _ ih => rw [hstep_z]; exact .step e ih

/-- **The invariant of the reachable states** (sec-annex-d-async-row08-handle). -/
theorem hreach_inv {R : Type} {A : App V} (hA : A.WF) {H : HP V R} {h : HSt V} (hr : HReach A H h) : HInv A H h := by
  refine ⟨hreach_zreach hr, ?_⟩
  induction hr with
  | init =>
    have hE := postE_spec hA (H.fp A) ⟨init A, [], []⟩ (st := init A) .init
    exact hfinish_inv A H (hlog_nil A H (init A)) (Follows.refl _) (fun _ h => by cases h) hE
      (fun B hB _ => hE.complete B hB (by simp))
  | step e hr ih =>
    rename_i h0
    have hz := hreach_zreach hr
    have hE := postE_spec hA (H.fp A) h0.z (st := step A h0.z.st e) (.step e (zreach_reach hA hz))
    have hm : ∀ B ∈ h0.z.failed, B ∈ (postE A (H.fp A) h0.z (step A h0.z.st e)).1.failed := by
      rw [postE_fst]; exact zstep_failed_mono hA hz e
    exact hfinish_inv A H ih (follows_step A _ e) hm hE (fun B hB hB0 => hE.complete B hB hB0)

/-! ## Theorems -/

section Theorems

variable {R : Type} {A : App V} {H : HP V R} {h : HSt V}

/-- **The history of the run** (sec-annex-d-async-row08-handle): in every reachable state, the
  states kept at the start of the rounds of the inputs of this run are reachable states of the
  machine, each followed by the later ones and by the current state (`Follows`: the log of the
  machine only grows, and the committed values change only with a logged commit or reveal). -/
theorem row08_handle_trace (hA : A.WF) (hr : HReach A H h) :
    (∀ q ∈ h.tr, Reach A q.2 ∧ Follows q.2 h.z.st) ∧ h.tr.Pairwise (fun a b => Follows a.2 b.2) :=
  ⟨(hreach_inv hA hr).log.trace, (hreach_inv hA hr).log.run⟩

theorem render_unique (hA : A.WF) (hr : HReach A H h) {B : Nat} {v w : V} (hv : HEv.render B v ∈ h.log)
    (hw : HEv.render B w ∈ h.log) : v = w := by
  have := nodup_filterMap_unique (hreach_inv hA hr).log.nodup.2.1 hv hw rfl rfl
  cases this; rfl

theorem onerror_unique (hA : A.WF) (hr : HReach A H h) {B : Nat} {v w : V} (hv : HEv.onerror B v ∈ h.log)
    (hw : HEv.onerror B w ∈ h.log) : v = w := by
  have := nodup_filterMap_unique (hreach_inv hA hr).log.nodup.1 hv hw rfl rfl
  cases this; rfl

/-- **`onerror` is called with the error the boundary takes in this run** (svelte-boundary.onerror,
  svelte-boundary.able, svelte-boundary.nested, async.error.boundary, sec-boundaryhandleerror,
  sec-boundaryfail; sec-annex-d-async-row08-handle): in every reachable state, every call of
  `onerror` of a boundary `B` in the log is a call for a failed boundary other than the root that is
  able to handle errors and whose `onerror` is callable, with the transformed value of the rejection
  committed, in a state of the history of this run, by an expression `j` that was not destroyed
  then and of which `B` is the innermost enclosing boundary able to handle errors. -/
theorem row08_handle_onerror (hA : A.WF) (hN : NestWF A H.bpar) (hr : HReach A H h) {B : Nat} {v : V}
    (hv : HEv.onerror B v ∈ h.log) :
    B ∈ h.z.failed ∧ B ≠ 0 ∧ H.able B = true ∧ H.J.nullish (H.onerror B) = false ∧
      H.J.callable (H.onerror B) = true ∧
      ∃ j < A.nA, BAnc H.bpar B (A.nb j) ∧
        (∀ D, D ≠ 0 → H.able D = true → BAnc H.bpar D (A.nb j) → BAnc H.bpar D B) ∧
        ∃ q ∈ h.tr, Follows q.2 h.z.st ∧ dz (H.fp A).inB q.1 j = false ∧
          ∃ c, q.2.shown j = some c ∧ H.isRej c.val = true ∧ v = H.tf c.val := by
  have I := (hreach_inv hA hr).log
  obtain ⟨h0, hn, hc, j, hj, he, q, hq, hd, c, hcs, hrj, hvc⟩ := I.onerror B v hv
  obtain ⟨i1, i2, i3, _⟩ := heb_spec (hnd := H.able) hN.bpar_lt (A.nb j)
  rw [he] at i1 i2 i3
  exact ⟨I.failedOf _ hv B (.inl rfl), h0, i2.resolve_left h0, hn, hc, j, hj, i1, i3, q, hq, (I.trace q hq).2, hd,
    c, hcs, hrj, hvc⟩

/-- **An `onerror` that is not callable throws, and the `failed` snippet is not rendered**
  (sec-boundaryfail steps 4 and 5, svelte-boundary.onerror-throws, svelte-boundary.able;
  sec-annex-d-async-row08-handle): in every reachable state, when the log records that the call of
  the `onerror` of `B` threw because it is not callable and that the TypeError was passed to `T`,
  `B` is a failed boundary other than the root whose `onerror` is neither undefined nor null nor
  callable (for example `false` or `0` with a truthy `failed`), `onerror` was not called and the
  `failed` snippet of `B` was not rendered, and `T` is the innermost boundary able to handle errors
  that encloses the parent of `B` (the root when there is none: the TypeError is thrown out of the
  flush). -/
theorem row08_handle_throw (hA : A.WF) (hN : NestWF A H.bpar) (hr : HReach A H h) {B T : Nat}
    (hv : HEv.throwOn B T ∈ h.log) :
    B ∈ h.z.failed ∧ B ≠ 0 ∧ H.J.nullish (H.onerror B) = false ∧ H.J.callable (H.onerror B) = false ∧
      (∀ v, HEv.onerror B v ∉ h.log) ∧ (∀ v, HEv.render B v ∉ h.log) ∧
      BAnc H.bpar T (H.bpar B) ∧ (T = 0 ∨ H.able T = true) ∧
      (∀ D, D ≠ 0 → H.able D = true → BAnc H.bpar D (H.bpar B) → BAnc H.bpar D T) := by
  have I := (hreach_inv hA hr).log
  obtain ⟨h0, hn, hc, rfl⟩ := I.throwOn B T hv
  obtain ⟨i1, i2, i3, _⟩ := heb_spec (hnd := H.able) hN.bpar_lt (H.bpar B)
  refine ⟨I.failedOf _ hv B (.inr (.inr (.inr (.inr rfl)))), h0, hn, hc, fun v hv' => ?_, fun v hv' => ?_, i1, i2, i3⟩
  · have := (I.onerror B v hv').2.2.1
    rw [hc] at this; cases this
  · rcases (I.render B v hv').2.2.1 with h' | h'
    · rw [hn] at h'; cases h'
    · rw [hc] at h'; cases h'

/-- **The `failed` snippet is rendered with the error the boundary takes in this run**
  (svelte-boundary.failed, svelte-boundary.failed-falsy, svelte-boundary.onerror-only,
  svelte-boundary.onerror-throws, sec-boundaryfail step 6; sec-annex-d-async-row08-handle): in every
  reachable state, every rendering of the `failed` snippet of `B` is for a failed boundary other
  than the root whose `failed` property is truthy and whose `onerror` is undefined, null or
  callable, with the transformed value of the rejection committed, in a state of the history of this
  run, by an expression not destroyed then of which `B` is the innermost enclosing boundary able to
  handle errors; when `onerror` is not undefined or null, it was called before with the same value. -/
theorem row08_handle_render (hA : A.WF) (hN : NestWF A H.bpar) (hr : HReach A H h) {B : Nat} {v : V}
    (hv : HEv.render B v ∈ h.log) :
    B ∈ h.z.failed ∧ B ≠ 0 ∧ H.J.truthy (H.failed B) = true ∧
      (H.J.nullish (H.onerror B) = true ∨ H.J.callable (H.onerror B) = true) ∧
      (H.J.nullish (H.onerror B) = false → HEv.onerror B v ∈ h.log ∧ Before h.log (.onerror B v) (.render B v)) ∧
      ∃ j < A.nA, BAnc H.bpar B (A.nb j) ∧
        (∀ D, D ≠ 0 → H.able D = true → BAnc H.bpar D (A.nb j) → BAnc H.bpar D B) ∧
        ∃ q ∈ h.tr, Follows q.2 h.z.st ∧ dz (H.fp A).inB q.1 j = false ∧
          ∃ c, q.2.shown j = some c ∧ H.isRej c.val = true ∧ v = H.tf c.val := by
  have I := (hreach_inv hA hr).log
  obtain ⟨h0, ht, hnc, j, hj, he, q, hq, hd, c, hcs, hrj, hvc⟩ := I.render B v hv
  obtain ⟨i1, _, i3, _⟩ := heb_spec (hnd := H.able) hN.bpar_lt (A.nb j)
  rw [he] at i1 i3
  refine ⟨I.failedOf _ hv B (.inr (.inl rfl)), h0, ht, hnc, fun hn => ?_, j, hj, i1, i3, q, hq, (I.trace q hq).2, hd,
    c, hcs, hrj, hvc⟩
  have hbf := ((I.order B v).2 hv).2 hn
  obtain ⟨l1, l2, l3, hl⟩ := id hbf
  exact ⟨by rw [hl]; simp, hbf⟩

/-- **The content is removed before `onerror` and the `failed` snippet** (svelte-boundary.remove-content,
  svelte-boundary.failed, sec-boundaryhandleerrornow step 1; sec-annex-d-async-row08-handle): in
  every reachable state, the removal of the content of `B` comes before the call of its `onerror` and
  the rendering of its `failed` snippet in the log. These orders hold by the construction of the
  boundary task, which transcribes the algorithms; they are not counted as formalization
  (sec-annex-d-async-row08c-not-proved). -/
theorem row08_handle_order (hA : A.WF) (hr : HReach A H h) (B : Nat) (v : V) :
    (HEv.onerror B v ∈ h.log → Before h.log (.remove B) (.onerror B v)) ∧
    (HEv.render B v ∈ h.log → Before h.log (.remove B) (.render B v)) :=
  ⟨(hreach_inv hA hr).log.order B v |>.1, fun hv => (((hreach_inv hA hr).log.order B v).2 hv).1⟩

/-- **At most once** (svelte-boundary.onerror, svelte-boundary.failed, async.error.no-boundary;
  sec-annex-d-async-row08-handle): in every reachable state, the log has at most one call of
  `onerror`, one throwing call of `onerror`, one rendering of the `failed` snippet and one removal of
  the content per boundary, and at most one error thrown out of the flush (the model does not follow
  the specification after it). The model has no `reset` (svelte-boundary.reset), so a boundary takes
  at most one error. -/
theorem row08_handle_once (hA : A.WF) (hr : HReach A H h) :
    (h.log.filterMap onB).Nodup ∧ (h.log.filterMap rdB).Nodup ∧ (h.log.filterMap rmB).Nodup ∧
      (h.log.filterMap thB).Nodup ∧ (h.log.filterMap ucB).length ≤ 1 := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := (hreach_inv hA hr).log.nodup
  refine ⟨n1, n2, n3, n5, ?_⟩
  have hz : ∀ x ∈ h.log.filterMap ucB, x = 0 := by
    intro x hx
    obtain ⟨e, _, he⟩ := List.mem_filterMap.1 hx
    cases e <;> simp [ucB] at he
    exact he.symm
  generalize h.log.filterMap ucB = l at n4 hz
  match l, n4, hz with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: _, n, hz' =>
    exfalso
    exact (List.nodup_cons.1 n).1 (by rw [hz' a (by simp), ← hz' b (by simp)]; simp)

/-- **A boundary that takes an error and is not destroyed calls `onerror` or renders its `failed`
  snippet** (svelte-boundary.onerror, svelte-boundary.failed, svelte-boundary.failed-falsy,
  svelte-boundary.onerror-only, svelte-boundary.onerror-throws, svelte-boundary.able,
  svelte-boundary.remove-content; sec-boundaryfail; sec-annex-d-async-row08-handle): in every
  reachable state, every failed boundary other than the root has had its content removed; if no
  other failed boundary (other than the root) encloses it, `onerror` has been called when it is
  callable, its call has thrown when it is neither undefined nor null nor callable, and the `failed`
  snippet has been rendered when `failed` is truthy and `onerror` did not throw; and, since the
  boundary is able to handle errors, ToBoolean of undefined and null is false and a callable value
  is truthy, one of the three has happened. -/
theorem row08_handle_called (hA : A.WF) (hN : NestWF A H.bpar) (hL : H.J.Lawful) (hr : HReach A H h) {B : Nat}
    (hB : B ∈ h.z.failed) (h0 : B ≠ 0) (hh : hidB H.bpar h.z.failed (H.bpar B) = false) :
    HEv.remove B ∈ h.log ∧
      (H.J.callable (H.onerror B) = true → ∃ v, HEv.onerror B v ∈ h.log) ∧
      (H.J.nullish (H.onerror B) = false → H.J.callable (H.onerror B) = false →
        HEv.throwOn B (heb H.bpar H.able (H.bpar B)) ∈ h.log) ∧
      (H.J.truthy (H.failed B) = true → (H.J.nullish (H.onerror B) = true ∨ H.J.callable (H.onerror B) = true) →
        ∃ v, HEv.render B v ∈ h.log) ∧
      ((∃ v, HEv.onerror B v ∈ h.log) ∨ (∃ v, HEv.render B v ∈ h.log) ∨ ∃ T, HEv.throwOn B T ∈ h.log) := by
  have I := hreach_inv hA hr
  obtain ⟨r, hr'⟩ := (I.log.complete B hB).2 h0
  obtain ⟨o1, o2, o3⟩ := hr' hh
  have hcn : H.J.callable (H.onerror B) = true → H.J.nullish (H.onerror B) = false := by
    intro hc
    cases hn : H.J.nullish (H.onerror B)
    · rfl
    · have := hL.1 _ hn; rw [hL.2 _ hc] at this; cases this
  have o1' : H.J.callable (H.onerror B) = true → ∃ v, HEv.onerror B v ∈ h.log := fun hc => o1 (hcn hc) hc
  have o2' : H.J.nullish (H.onerror B) = false → H.J.callable (H.onerror B) = false →
      HEv.throwOn B (heb H.bpar H.able (H.bpar B)) ∈ h.log := by
    intro hn hc
    obtain ⟨T, hT⟩ := o2 hn hc
    have := (I.log.throwOn B T hT).2.2.2
    subst this
    exact hT
  refine ⟨r, o1', o2', o3, ?_⟩
  obtain ⟨_, _, _, ha, _⟩ := row08_nest_failed hA hN I.zr hB
  have hab : H.able B = true := ha h0
  cases hn : H.J.nullish (H.onerror B)
  · cases hc : H.J.callable (H.onerror B)
    · exact .inr (.inr ⟨_, o2' hn hc⟩)
    · exact .inl (o1' hc)
  · have hf : H.J.truthy (H.onerror B) = false := hL.1 _ hn
    unfold HP.able at hab
    rw [hf, Bool.false_or] at hab
    exact .inr (.inl (o3 hab (.inl hn)))

/-- **An error that no boundary handles is thrown out of the flush** (async.error.no-boundary,
  svelte-boundary.no-handler, svelte-boundary.able; sec-annex-d-async-row08-handle): in every
  reachable state, the log has an error thrown out of the flush exactly when the root has failed, at
  most one, and it is the rejection committed, in a state of the history of this run, by an
  expression not destroyed then that no boundary able to handle errors encloses. After it the model
  no longer follows the specification. -/
theorem row08_handle_uncaught (hA : A.WF) (hN : NestWF A H.bpar) (hr : HReach A H h) :
    ((∃ v, HEv.uncaught v ∈ h.log) ↔ 0 ∈ h.z.failed) ∧
    ∀ v, HEv.uncaught v ∈ h.log → ∃ j < A.nA, (∀ D, D ≠ 0 → H.able D = true → ¬ BAnc H.bpar D (A.nb j)) ∧
      ∃ q ∈ h.tr, Follows q.2 h.z.st ∧ dz (H.fp A).inB q.1 j = false ∧
        ∃ c, q.2.shown j = some c ∧ H.isRej c.val = true ∧ v = c.val := by
  have I := (hreach_inv hA hr).log
  refine ⟨⟨fun ⟨v, hv⟩ => I.failedOf _ hv 0 (.inr (.inr (.inr (.inl rfl)))), fun h0 => (I.complete 0 h0).1 rfl⟩, ?_⟩
  intro v hv
  obtain ⟨j, hj, he, q, hq, hd, c, hcs, hrj, hvc⟩ := I.uncaught v hv
  obtain ⟨_, _, _, i4⟩ := heb_spec (hnd := H.able) hN.bpar_lt (A.nb j)
  exact ⟨j, hj, i4.1 he, q, hq, (I.trace q hq).2, hd, c, hcs, hrj, hvc⟩

end Theorems

/-! ## The DOM with the `failed` snippets and their arguments -/

/-- The argument with which the `failed` snippet of `B` was rendered (sec-boundaryfail step 6;
  sec-annex-d-async-row08-handle). -/
def argOf (log : List (HEv V)) (B : Nat) : Option V :=
  log.findSome? (fun e => match e with
    | .render C v => if C = B then some v else none
    | _ => none)

/-- A token of the DOM with the `failed` snippets (sec-annex-d-async-row08-handle): a token of
  `domN` other than the place of a `failed` snippet, or the `failed` snippet of `B` rendered with its
  argument (svelte-boundary.failed). -/
inductive HTok (V : Type) where
  | n (t : NTok V)
  | snip (B : Nat) (v : Option V)

/-- The tokens of one token of `domN` (svelte-boundary.failed, svelte-boundary.failed-falsy,
  svelte-boundary.onerror-only; sec-annex-d-async-row08-handle): a failed boundary shows its
  `failed` snippet with its argument when `failed` is truthy, and nothing otherwise. -/
def htok {R : Type} (H : HP V R) (log : List (HEv V)) : NTok V → List (HTok V)
  | .z (.failed B) => if H.J.truthy (H.failed B) then [.snip B (argOf log B)] else []
  | t => [.n t]

/-- The DOM with the `failed` snippets and their arguments (sec-annex-d-async-row08-handle). -/
def domH {R : Type} (A : App V) (H : HP V R) (h : HSt V) : List (HTok V) := (domN A h.z).flatMap (htok H h.log)

theorem argOf_some {log : List (HEv V)} {B : Nat} {v : V} (h : argOf log B = some v) : HEv.render B v ∈ log := by
  obtain ⟨e, he, hf⟩ := List.exists_of_findSome?_eq_some h
  cases e with
  | render C w =>
    simp only at hf
    split at hf
    · rename_i hc; cases hf; subst hc; exact he
    · cases hf
  | _ => cases hf

theorem argOf_of {log : List (HEv V)} {B : Nat} {v : V} (h : HEv.render B v ∈ log) : ∃ w, argOf log B = some w := by
  cases hn : argOf log B with
  | none =>
    exfalso
    have := List.findSome?_eq_none_iff.1 hn _ h
    simp at this
  | some w => exact ⟨w, rfl⟩

theorem mem_htok_snip {R : Type} {H : HP V R} {log : List (HEv V)} {t : NTok V} {B : Nat} {w : Option V}
    (h : HTok.snip B w ∈ htok H log t) : t = .z (.failed B) ∧ H.J.truthy (H.failed B) = true ∧ w = argOf log B := by
  unfold htok at h
  split at h
  · split at h
    · rename_i ht; simp only [List.mem_singleton, HTok.snip.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, ht, rfl⟩
    · cases h
  · simp at h

/-- **The `failed` snippets shown and their arguments** (svelte-boundary.failed,
  svelte-boundary.failed-falsy, svelte-boundary.onerror-only, svelte-boundary.remove-content,
  async.error.boundary; sec-annex-d-async-row08-handle): in every reachable state in which the root
  content is shown, the root has not failed and no call of `onerror` has thrown (after which the
  model no longer follows the specification), the DOM shows the `failed` snippet of `B`, with the
  argument `v`, exactly when `B` is a visible failed boundary of the template (not inside another
  failed boundary nor in content that shows a `pending` snippet, `row08_nest_dom`), its `failed`
  property is truthy, and the snippet was rendered with `v`, which is the transformed value of the
  committed rejection of an expression it handles (`row08_handle_render`). -/
theorem row08_handle_dom {R : Type} {A : App V} {H : HP V R} {h : HSt V} (hA : A.WF) (hN : NestWF A H.bpar)
    (hr : HReach A H h) (h0 : 0 ∈ h.z.st.rev) (h0f : 0 ∉ h.z.failed) (hth : ∀ C T, HEv.throwOn C T ∉ h.log)
    (B : Nat) (w : Option V) :
    HTok.snip B w ∈ domH A H h ↔
      Mark.fl B ∈ (tMarks A.tmpl).filter (visM A H.bpar h.z.failed h.z.st.rev) ∧ H.J.truthy (H.failed B) = true ∧
        ∃ v, w = some v ∧ HEv.render B v ∈ h.log := by
  have I := hreach_inv hA hr
  obtain ⟨_, hm, _⟩ := row08_nest_dom hA hN I.zr h0
  have hmark : Mark.fl B ∈ (tMarks A.tmpl).filter (visM A H.bpar h.z.failed h.z.st.rev) ↔ NTok.z (.failed B) ∈ domN A h.z := by
    rw [← hm, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hmk⟩
      cases t with
      | aw j v => cases hmk
      | z t => cases t with
        | d _ => cases hmk
        | failed C => cases hmk; exact ht
    · intro ht; exact ⟨_, ht, rfl⟩
  -- a visible failed boundary has rendered its snippet when `failed` is truthy
  have hvis : Mark.fl B ∈ (tMarks A.tmpl).filter (visM A H.bpar h.z.failed h.z.st.rev) →
      H.J.truthy (H.failed B) = true → ∃ v, HEv.render B v ∈ h.log := by
    intro hv ht
    have hv2 := (List.mem_filter.1 hv).2
    simp only [visM, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hv2
    have hB0 : B ≠ 0 := fun h' => h0f (h' ▸ hv2.1.1)
    obtain ⟨_, hr'⟩ := (I.log.complete B hv2.1.1).2 hB0
    obtain ⟨_, o2, o3⟩ := hr' hv2.1.2
    refine o3 ht ?_
    cases hn : H.J.nullish (H.onerror B)
    · cases hc : H.J.callable (H.onerror B)
      · obtain ⟨T, hT⟩ := o2 hn hc
        exact absurd hT (hth B T)
      · exact .inr rfl
    · exact .inl rfl
  constructor
  · intro hs
    obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
    obtain ⟨rfl, htr, rfl⟩ := mem_htok_snip hst
    have hv := hmark.2 ht
    obtain ⟨v, hv'⟩ := hvis hv htr
    obtain ⟨u, hu⟩ := argOf_of hv'
    exact ⟨hv, htr, u, hu, argOf_some hu⟩
  · rintro ⟨hv, htr, v, rfl, hrv⟩
    obtain ⟨u, hu⟩ := argOf_of hrv
    have := render_unique hA hr (argOf_some hu) hrv
    subst this
    refine List.mem_flatMap.2 ⟨_, hmark.1 hv, ?_⟩
    simp [htok, htr, hu]

end SvelteAsync.Full.Row08
