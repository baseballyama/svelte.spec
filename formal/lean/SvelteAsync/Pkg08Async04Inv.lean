/-
  Annex D.9 (SvelteAsync), work package 08-async-04: invariants of the batches of
  `Pkg08Async04Machine.lean`. `Inv` holds in every reachable state: every evaluation is a run of its
  code; the dependencies of the committed evaluations have the committed values, and those of the
  evaluations of an open batch the values of its view, whether they were read before or after an
  await (async.batch.rebase, async.derived.rerun); and the writes to a source are ordered
  (sec-async-batch-view).
-/
import SvelteAsync.Pkg08Async04Machine

namespace SvelteAsync.Full.Pkg08Async04

open SvelteReactivity (Sig Graph trueVal)
open SvelteAsync (Rid)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Evaluations -/

omit [DecidableEq V] [Inhabited V] in
/-- The dependencies that a segment records have the values of its view (async.expr.context-restored). -/
theorem exec_deps (W : World V) : ∀ (q : EP V) (i : Nat) (e : E V), (∀ d ∈ e.deps, W.view d.1 = d.2) →
    ∀ d ∈ (exec W q i e).deps, W.view d.1 = d.2
  | .ret _, _, _, h => h
  | .throw _, _, _, h => h
  | .await _ _ _, _, _, h => h
  | .join _ _ _, _, _, h => h
  | .read s hw k, i, e, h => by
    simp only [exec]
    refine exec_deps W _ i _ ?_
    intro d hd
    simp only [noteRead] at hd
    split at hd
    · next hc =>
      rcases List.mem_append.1 hd with hd | hd
      · exact h d hd
      · simp only [List.mem_singleton] at hd
        subst hd
        simp [hc.2]
    · exact h d hd
  | .getSig k, i, e, h => by
    simp only [exec]
    exact exec_deps W _ i _ h
  | .use u k, i, e, h => by
    simp only [exec]
    split
    · exact exec_deps W _ i _ h
    · exact exec_deps W _ i _ h
  | .spawn f k, i, e, h => by
    simp only [exec]
    exact exec_deps W _ i _ (exec_deps W f _ _ h)
  | .mark b k, i, e, h => by
    simp only [exec]
    exact exec_deps W _ i _ h

omit [DecidableEq V] [Inhabited V] in
/-- The dependencies of an evaluation that has just started have the values of its view
  (sec-createasyncexpression, step 2.b). -/
theorem start_deps (W : World V) (p : EP V) : ∀ d ∈ (start W p).deps, W.view d.1 = d.2 :=
  exec_deps W p 0 _ (by simp)

omit [DecidableEq V] [Inhabited V] in
/-- An evaluation that has finished keeps its outcome and its dependencies (sec-settlerun, step 2), even
  if functions that it has called go on. -/
theorem resume_done (W : World V) (i : Nat) (inp : Except String V) {e : E V} (h : e.out.isSome = true) :
    (resume W i inp e).out = e.out ∧ (resume W i inp e).deps = e.deps := by
  obtain ⟨r, ho⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 ho
  by_cases hi : i = 0
  · subst hi
    have : resume W 0 inp e = e := by
      simp only [resume, hq]
      cases q <;> simp_all [EP.res]
    rw [this]; exact ⟨rfl, rfl⟩
  · refine ⟨?_, (resume_function W inp e hi).1⟩
    have key : ∀ m r q, i < e.ths.length → (e.wake W i m r q).out = e.out := by
      intro m r q hl
      simp only [E.out, E.wake]
      rw [(act_congr ((exec_frame W q i { e.move i (.aw m r) q with sync := false } (by simpa [E.move] using hl)).2 0
        (by simp only [E.move, List.length_set]; omega) (Ne.symm hi))).2]
      simp only [E.code, E.move]
      rw [List.getElem?_set_ne hi]
    simp only [resume]
    split
    · next hc => exact key _ _ _ (code_lt hc)
    · next hc =>
      split
      · exact key _ _ _ (code_lt hc)
      · rfl
    · rfl

theorem pre_get {α} {l l' : List α} (h : l <+: l') {i : Nat} {a : α} (ha : l[i]? = some a) : l'[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]
  exact ha

/-- Every evaluation is a run of the code of its async signal (sec-createasyncexpression). -/
def EvsOk (c : Cmp V) (evs : List (Nat × E V)) : Prop :=
  ∀ (e j : Nat) (x : E V), evs[e]? = some (j, x) → Runs c.dev (c.prog j) x ∧ j < c.n

/-- The evaluations that `f` gives are evaluations of their async signals (sec-createasyncexpression). -/
def CurOk (evs : List (Nat × E V)) (f : Nat → Option Nat) : Prop := ∀ j e, f j = some e → ∃ x, evs[e]? = some (j, x)

omit [DecidableEq V] [Inhabited V] in
theorem CurOk.mono {evs evs' : List (Nat × E V)} {f : Nat → Option Nat} (h : CurOk evs f) (he : evs <+: evs') : CurOk evs' f :=
  fun j e hj => let ⟨x, hx⟩ := h j e hj; ⟨x, pre_get he hx⟩

omit [Inhabited V] in
theorem depsOk_mono {evs evs' : List (Nat × E V)} (he : evs <+: evs') {e : Nat} {y : Nat × E V} (hy : evs[e]? = some y)
    (σ : Key → V) : depsOk evs' e σ = depsOk evs e σ := by
  simp [depsOk, hy, pre_get he hy]

omit [Inhabited V] in
theorem depsOk_iff {evs : List (Nat × E V)} {e : Nat} {σ : Key → V} :
    depsOk evs e σ = true ↔ ∃ y, evs[e]? = some y ∧ ∀ d ∈ y.2.deps, σ d.1 = d.2 := by
  simp only [depsOk]
  split
  · next x hx => simp [hx]
  · next hx => simp [hx]

omit [DecidableEq V] [Inhabited V] in
theorem finished_iff {evs : List (Nat × E V)} {e : Nat} :
    finished evs e = true ↔ ∃ y, evs[e]? = some y ∧ y.2.out.isSome = true := by
  simp only [finished]
  split
  · next x hx => simp [hx]
  · next hx => simp [hx]

/-- What holds of the evaluations of a batch (sec-settlerun): they are evaluations of their async signals;
  `last` is a finished one, there is none without a current one, and a current one that has finished
  is the last one. -/
structure BatOk (evs : List (Nat × E V)) (b : Bat V) : Prop where
  cur : CurOk evs b.cur
  last : ∀ j e, b.last j = some e → (∃ x, evs[e]? = some (j, x)) ∧ finished evs e = true
  none : ∀ j, b.cur j = none → b.last j = none
  fin : ∀ j e, b.cur j = some e → finished evs e = true → b.last j = some e

/-- The committed evaluations have finished (sec-commitbatch, step 6). -/
def ShownOk (evs : List (Nat × E V)) (shown : Nat → Option Nat) : Prop :=
  ∀ j e, shown j = some e → (∃ x, evs[e]? = some (j, x)) ∧ finished evs e = true

omit [DecidableEq V] [Inhabited V] in
theorem at_mono {evs evs' : List (Nat × E V)} (he : evs <+: evs') {e : Nat} {y : Nat × E V} (hy : evs[e]? = some y) :
    outAt evs' e = outAt evs e ∧ finished evs' e = finished evs e := by
  simp [outAt, finished, hy, pre_get he hy]

omit [DecidableEq V] [Inhabited V] in
theorem BatOk.mono {evs evs' : List (Nat × E V)} {b : Bat V} (h : BatOk evs b) (he : evs <+: evs') : BatOk evs' b where
  cur := h.cur.mono he
  last j e hj := by
    obtain ⟨⟨x, hx⟩, hf⟩ := h.last j e hj
    exact ⟨⟨x, pre_get he hx⟩, (at_mono he hx).2.trans hf⟩
  none := h.none
  fin j e hj hf := by
    obtain ⟨x, hx⟩ := h.cur j e hj
    exact h.fin j e hj ((at_mono he hx).2 ▸ hf)

omit [DecidableEq V] [Inhabited V] in
theorem ShownOk.mono {evs evs' : List (Nat × E V)} {f : Nat → Option Nat} (h : ShownOk evs f) (he : evs <+: evs') : ShownOk evs' f :=
  fun j e hj => by
    obtain ⟨⟨x, hx⟩, hf⟩ := h j e hj
    exact ⟨⟨x, pre_get he hx⟩, (at_mono he hx).2.trans hf⟩

/-! ## Validation -/

omit [DecidableEq V] [Inhabited V] in
/-- An evaluation of an included batch is one of an earlier open batch (sec-async-batch-view). -/
theorem included_cur {older : List (Bat V)} {b : Bat V} {e : Nat} {f : Bat V → Option Nat}
    (h : (included older b).findSome? f = some e) : ∃ a ∈ included older b, a ∈ older ∧ f a = some e := by
  obtain ⟨a, ha, h⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨a, ha, (List.mem_filter.1 ha).1, h⟩

omit [DecidableEq V] [Inhabited V] in
theorem used_ok {evs : List (Nat × E V)} {older : List (Bat V)} {b : Bat V} (h1 : CurOk evs b.cur) (h4 : ∀ a ∈ older, BatOk evs a)
    {j e : Nat} (h : used older b j = some e) : ∃ x, evs[e]? = some (j, x) := by
  simp only [used, Option.or_eq_some_iff] at h
  rcases h with h | ⟨_, h⟩
  · exact h1 j e h
  · obtain ⟨a, _, ha, hae⟩ := included_cur h
    exact (h4 a ha).cur j e hae

/-- Two batches with the same writes: validation changes only the evaluations (sec-commitbatch, step 1). -/
structure Same (b b' : Bat V) : Prop where
  ids : b'.ids = b.ids
  ws : b'.ws = b.ws
  fork : b'.fork = b.fork
  mount : b'.mount = b.mount

omit [DecidableEq V] [Inhabited V] in
theorem Same.refl (b : Bat V) : Same b b := ⟨rfl, rfl, rfl, rfl⟩
omit [DecidableEq V] [Inhabited V] in
theorem Same.trans {a b d : Bat V} (h : Same a b) (h' : Same b d) : Same a d :=
  ⟨h'.ids.trans h.ids, h'.ws.trans h.ws, h'.fork.trans h.fork, h'.mount.trans h.mount⟩

omit [DecidableEq V] [Inhabited V] in
theorem included_eq {b b' : Bat V} (h : Same b b') (older : List (Bat V)) : included older b' = included older b := by
  simp only [included, overlap, h.ws]

omit [DecidableEq V] [Inhabited V] in
theorem outs_eq {evs evs' : List (Nat × E V)} {shown : Nat → Option Nat} {older : List (Bat V)} {b b' : Bat V} (hs : Same b b')
    (he : evs <+: evs') {k : Nat} (hl : b'.last k = b.last k) (h1 : ∀ e, b.last k = some e → ∃ x, evs[e]? = some (k, x))
    (h2 : ShownOk evs shown) (h4 : ∀ a ∈ older, BatOk evs a) :
    asyOut evs' shown older b' k = asyOut evs shown older b k ∧ asyOwn evs' shown b' k = asyOwn evs shown b k ∧
      (shown k).bind (outAt evs') = (shown k).bind (outAt evs) := by
  have h3 : (shown k).bind (outAt evs') = (shown k).bind (outAt evs) := by
    cases hk : shown k with
    | none => rfl
    | some e => obtain ⟨⟨x, hx⟩, _⟩ := h2 k e hk; exact (at_mono he hx).1
  simp only [asyOut, asyOwn, hl, included_eq hs, h3]
  cases hb : b.last k with
  | some e => obtain ⟨x, hx⟩ := h1 e hb; simp [(at_mono he hx).1]
  | none =>
    refine ⟨?_, rfl, trivial⟩
    cases hi : (included older b).findSome? (fun a => a.last k) with
    | none => rfl
    | some e =>
      obtain ⟨a, _, ha, hae⟩ := included_cur hi
      obtain ⟨⟨x, hx⟩, _⟩ := (h4 a ha).last k e hae
      exact (at_mono he hx).1

omit [DecidableEq V] [Inhabited V] in
theorem srcs_eq (done : Nat → V × Nat) {b b' : Bat V} (h : Same b b') (older : List (Bat V)) :
    viewSrc done older b' = viewSrc done older b ∧ ownSrc done b' = ownSrc done b := by
  constructor <;> funext s
  · simp only [viewSrc, h.ws, included_eq h]
  · simp only [ownSrc, h.ws]

omit [DecidableEq V] in
theorem keyVals_congr {f : Sig → V} {g g' : Nat → Option (Except String V)} {j : Nat} (h : ∀ k < j, g' k = g k) :
    keyVals f g' j = keyVals f g j := by
  funext k
  cases k with
  | sig s => rfl
  | asy k =>
    simp only [keyVals]
    split
    · next hk => rw [h k hk]
    · rfl

/-- What decides whether async signal `j` must be evaluated (sec-async-batch-view): the writes of the
  batches, the evaluation of `j`, and the outcomes of the async signals before `j`. -/
theorem needs_eq (done : Nat → V × Nat) {shown : Nat → Option Nat} (c : Cmp V) {older : List (Bat V)} {b b' : Bat V}
    {evs evs' : List (Nat × E V)} (hs : Same b b') (he : evs <+: evs') {j : Nat} (hc : b'.cur j = b.cur j)
    (hl : ∀ k < j, b'.last k = b.last k) (h1 : BatOk evs b) (h2 : ShownOk evs shown) (h4 : ∀ a ∈ older, BatOk evs a) :
    needs done shown c older b' evs' j = needs done shown c older b evs j := by
  have ho := fun k (hk : k < j) => outs_eq (b := b) (b' := b') hs he (hl k hk) (fun e h => (h1.last k e h).1) h2 h4
  have hu : used older b' j = used older b j := by simp only [used, hc, included_eq hs]
  have hv : viewK done evs' shown c older b' j = viewK done evs shown c older b j := by
    simp only [viewK, (srcs_eq done hs older).1]
    exact keyVals_congr (fun k hk => (ho k hk).1)
  have hw : ownK done evs' shown c b' j = ownK done evs shown c b j := by
    simp only [ownK, (srcs_eq done hs older).2]
    exact keyVals_congr (fun k hk => (ho k hk).2.1)
  simp only [needs, hu, hv, hw, hs.mount]
  cases h : used older b j with
  | some e => obtain ⟨x, hx⟩ := used_ok h1.cur h4 h; simp only [depsOk_mono he hx]
  | none =>
    cases hsj : shown j with
    | some e => obtain ⟨⟨x, hx⟩, _⟩ := h2 j e hsj; simp only [depsOk_mono he hx]
    | none =>
      simp only
      congr 1
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun k => imp_congr_right fun hk => ?_
      rw [(ho k (by have := List.mem_range.1 hk; omega)).1]

/-- One step of the validation of a batch (sec-commitbatch, step 1). -/
theorem valJ_spec (done : Nat → V × Nat) (glob : Nat → V) {shown : Nat → Option Nat} (c : Cmp V) (older : List (Bat V))
    (r : Bat V × List (Nat × E V)) (j : Nat) (hj : j < c.n) (h1 : BatOk r.2 r.1) (h2 : ShownOk r.2 shown) (h3 : EvsOk c r.2)
    (h4 : ∀ a ∈ older, BatOk r.2 a) :
    let r' := valJ done glob shown c older r j
    BatOk r'.2 r'.1 ∧ EvsOk c r'.2 ∧ r.2 <+: r'.2 ∧ Same r.1 r'.1 ∧ needs done shown c older r'.1 r'.2 j = false ∧
      (∀ i < j, needs done shown c older r'.1 r'.2 i = needs done shown c older r.1 r.2 i) ∧
      ∀ i, i ≠ j → r'.1.cur i = r.1.cur i := by
  simp only [valJ]
  split
  · next hn =>
    generalize hxe : start (worldOf done glob r.2 shown c older r.1 j r.2.length) (c.prog j) = x
    have hpre : r.2 <+: r.2 ++ [(j, x)] := List.prefix_append _ _
    have hnew : (r.2 ++ [(j, x)])[r.2.length]? = some (j, x) := List.getElem?_concat_length
    have hfx : finished (r.2 ++ [(j, x)]) r.2.length = x.out.isSome := by simp [finished]
    have hcur : ∀ i e, put r.1.cur j r.2.length i = some e → (i = j ∧ e = r.2.length) ∨ (i ≠ j ∧ r.1.cur i = some e) := by
      intro i e hi
      simp only [put] at hi
      split at hi
      · next h => exact .inl ⟨h, by simpa using hi.symm⟩
      · next h => exact .inr ⟨h, hi⟩
    have hsame : Same r.1 { r.1 with cur := put r.1.cur j r.2.length, last := if x.out.isSome then put r.1.last j r.2.length else r.1.last } :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hlast : ∀ k, k ≠ j → (if x.out.isSome then put r.1.last j r.2.length else r.1.last) k = r.1.last k := by
      intro k hk; split <;> simp [put, hk]
    have hb : BatOk (r.2 ++ [(j, x)])
        { r.1 with cur := put r.1.cur j r.2.length, last := if x.out.isSome then put r.1.last j r.2.length else r.1.last } := by
      have h1' := h1.mono hpre
      refine ⟨fun i e hi => ?_, fun i e hi => ?_, fun i hi => ?_, fun i e hi hf => ?_⟩
      · rcases hcur i e hi with ⟨rfl, rfl⟩ | ⟨_, hi⟩
        · exact ⟨x, hnew⟩
        · exact h1'.cur i e hi
      · simp only at hi
        split at hi
        · next ho =>
          simp only [put] at hi
          split at hi
          · next h => subst h; cases hi; exact ⟨⟨x, hnew⟩, hfx.trans ho⟩
          · exact h1'.last i e hi
        · exact h1'.last i e hi
      · simp only [put] at hi
        split at hi
        · simp at hi
        · next h => exact (hlast i h).trans (h1.none i hi)
      · rcases hcur i e hi with ⟨rfl, rfl⟩ | ⟨h, hi⟩
        · rw [hfx] at hf
          simp [hf, put]
        · exact (hlast i h).trans (h1'.fin i e hi hf)
    refine ⟨hb, ?_, hpre, hsame, ?_, fun i hi => ?_, fun i hi => by simp [put, hi]⟩
    · intro e i y hy
      rcases Nat.lt_or_ge e r.2.length with hl | hl
      · rw [List.getElem?_append_left hl] at hy
        exact h3 e i y hy
      · rw [List.getElem?_append_right hl] at hy
        have : e - r.2.length = 0 := by
          have := (List.getElem?_eq_some_iff.1 hy).1
          simpa using this
        simp only [this, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        exact ⟨hxe ▸ .start _ rfl, hj⟩
    · have hv : viewK done (r.2 ++ [(j, x)]) shown c older
          { r.1 with cur := put r.1.cur j r.2.length, last := if x.out.isSome then put r.1.last j r.2.length else r.1.last } j =
          viewK done r.2 shown c older r.1 j := by
        simp only [viewK]
        exact keyVals_congr (fun k hk => (outs_eq hsame hpre (hlast k (by omega)) (fun e h => (h1.last k e h).1) h2 h4).1)
      simp only [needs, used, put, ↓reduceIte, Option.some_or, Bool.not_eq_false']
      refine depsOk_iff.2 ⟨_, hnew, ?_⟩
      rw [show viewK done (r.2 ++ [(j, x)]) shown c older _ j = _ from hv, ← hxe]
      exact start_deps (worldOf done glob r.2 shown c older r.1 j r.2.length) (c.prog j)
    · exact needs_eq done c hsame hpre (by simp [put, Nat.ne_of_lt hi]) (fun k hk => hlast k (by omega)) h1 h2 h4
  · next hn => exact ⟨h1, h3, List.prefix_refl _, Same.refl _, by simpa using hn, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The evaluation of `j` that `b` uses, or else the committed one, has read a source or derived whose
  value is another one with the changes of the batch (async.derived.rerun). -/
def Stale (done : Nat → V × Nat) (shown : Nat → Option Nat) (c : Cmp V) (older : List (Bat V)) (b : Bat V)
    (evs : List (Nat × E V)) (j : Nat) : Prop :=
  ∃ e x s v, evs[e]? = some (j, x) ∧ (.sig s, v) ∈ x.deps ∧
    ((used older b j = some e ∧ vals c (viewSrc done older b) s ≠ v) ∨
      (used older b j = none ∧ shown j = some e ∧ vals c (ownSrc done b) s ≠ v))

theorem Stale.needs {done : Nat → V × Nat} {shown : Nat → Option Nat} {c : Cmp V} {older : List (Bat V)} {b : Bat V}
    {evs : List (Nat × E V)} {j : Nat} (h : Stale done shown c older b evs j) : needs done shown c older b evs j = true := by
  obtain ⟨e, x, s, v, hx, hd, h⟩ := h
  have key : ∀ σ : Key → V, σ (.sig s) ≠ v → (!depsOk evs e σ) = true := by
    intro σ hσ
    rw [Bool.not_eq_true', ← Bool.not_eq_true, depsOk_iff]
    rintro ⟨y, hy, hall⟩
    rw [hx, Option.some.injEq] at hy
    subst hy
    exact hσ (hall _ hd)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · simp only [Pkg08Async04.needs, h1]; exact key _ h2
  · simp only [Pkg08Async04.needs, h1, h2]; exact key _ h3

omit [DecidableEq V] in
theorem Stale.mono {done : Nat → V × Nat} {shown : Nat → Option Nat} {c : Cmp V} {older : List (Bat V)} {b b' : Bat V}
    {evs evs' : List (Nat × E V)} {j : Nat} (h : Stale done shown c older b evs j) (hs : Same b b') (he : evs <+: evs')
    (hc : b'.cur j = b.cur j) : Stale done shown c older b' evs' j := by
  obtain ⟨e, x, s, v, hx, hd, h⟩ := h
  refine ⟨e, x, s, v, pre_get he hx, hd, ?_⟩
  simpa only [used, hc, included_eq hs, (srcs_eq done hs older).1, (srcs_eq done hs older).2] using h

/-- The validation of a list of async signals, in their order (sec-commitbatch, step 1). -/
theorem foldl_spec (done : Nat → V × Nat) (glob : Nat → V) {shown : Nat → Option Nat} (c : Cmp V) (older : List (Bat V)) :
    ∀ (l : List Nat) (r : Bat V × List (Nat × E V)), l.Pairwise (· < ·) → (∀ j ∈ l, j < c.n) → BatOk r.2 r.1 → ShownOk r.2 shown →
      EvsOk c r.2 → (∀ a ∈ older, BatOk r.2 a) →
      let r' := l.foldl (valJ done glob shown c older) r
      BatOk r'.2 r'.1 ∧ EvsOk c r'.2 ∧ r.2 <+: r'.2 ∧ Same r.1 r'.1 ∧
        (∀ j, (j ∈ l ∨ (needs done shown c older r.1 r.2 j = false ∧ ∀ i ∈ l, j < i)) → needs done shown c older r'.1 r'.2 j = false) ∧
        (∀ j ∈ l, Stale done shown c older r.1 r.2 j → ∃ e b evs, r.2.length ≤ e ∧ Same r.1 b ∧
          r'.2[e]? = some (j, start (worldOf done glob evs shown c older b j e) (c.prog j)))
  | [], r, _, _, h1, _, h3, _ => ⟨h1, h3, List.prefix_refl _, Same.refl _, by simp, by simp⟩
  | j :: l, r, hp, hl, h1, h2, h3, h4 => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := valJ_spec done glob c older r j (hl j List.mem_cons_self) h1 h2 h3 h4
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := foldl_spec done glob (shown := shown) c older l (valJ done glob shown c older r j) hp2
      (fun i hi => hl i (List.mem_cons_of_mem _ hi)) a1 (h2.mono a3) a2 (fun a ha => (h4 a ha).mono a3)
    refine ⟨b1, b2, a3.trans b3, a4.trans b4, fun i hi => ?_, fun i hi hn => ?_⟩
    · apply b5
      rcases hi with hi | ⟨hi, hlt⟩
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact .inr ⟨a5, hp1⟩
        · exact .inl hi
      · exact .inr ⟨by rw [a6 i (hlt j List.mem_cons_self)]; exact hi, fun k hk => hlt k (List.mem_cons_of_mem _ hk)⟩
    · by_cases hij : i = j
      · subst hij
        refine ⟨r.2.length, r.1, r.2, Nat.le_refl _, Same.refl _, ?_⟩
        refine pre_get b3 ?_
        simp only [valJ, hn.needs, ↓reduceIte]
        exact List.getElem?_concat_length
      · obtain ⟨e, b, evs, q1, q2, q3⟩ := b6 i ((List.mem_cons.1 hi).resolve_left hij) (hn.mono a4 a3 (a7 i hij))
        exact ⟨e, b, evs, Nat.le_trans a3.length_le q1, a4.trans q2, q3⟩

/-- The two lists contain the same batches, up to their evaluations (sec-commitbatch, step 1). -/
def Sames : List (Bat V) → List (Bat V) → Prop
  | [], [] => True
  | b :: l, b' :: l' => Same b b' ∧ Sames l l'
  | _, _ => False

omit [Inhabited V] [DecidableEq V] in
theorem included_same {b b' : Bat V} (hb : Same b b') (s : Nat) : ∀ {l l' : List (Bat V)}, Sames l l' →
    (included l' b').findSome? (fun a => a.ws.lookup s) = (included l b).findSome? (fun a => a.ws.lookup s)
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id
  | a :: l, a' :: l', ⟨h1, h2⟩ => by
    have ih := included_same hb s h2
    simp only [included] at ih ⊢
    have : (!a'.fork && overlap a' b') = (!a.fork && overlap a b) := by rw [h1.fork, overlap, overlap, h1.ws, hb.ws]
    simp only [List.filter_cons, this]
    split
    · simp only [List.findSome?_cons, h1.ws, ih]
    · exact ih

omit [Inhabited V] [DecidableEq V] in
theorem viewSrc_same (done : Nat → V × Nat) {b b' : Bat V} (hb : Same b b') {l l' : List (Bat V)} (h : Sames l l') :
    viewSrc done l' b' = viewSrc done l b := by
  funext s
  simp only [viewSrc, hb.ws, included_same hb s h]

/-- Every open batch is valid in its view (sec-commitbatch, step 1): no async signal must be evaluated
  again in it. -/
def AllValid (done : Nat → V × Nat) (shown : Nat → Option Nat) (c : Cmp V) (evs : List (Nat × E V)) : List (Bat V) → Prop
  | [] => True
  | b :: older => (∀ j < c.n, needs done shown c older b evs j = false) ∧ AllValid done shown c evs older

theorem AllValid.mono {done : Nat → V × Nat} {shown : Nat → Option Nat} {c : Cmp V} {evs evs' : List (Nat × E V)}
    (he : evs <+: evs') (h2 : ShownOk evs shown) : ∀ {bs : List (Bat V)}, (∀ b ∈ bs, BatOk evs b) →
      AllValid done shown c evs bs → AllValid done shown c evs' bs
  | [], _, _ => trivial
  | b :: older, hb, ⟨h, h'⟩ =>
    ⟨fun j hj => by
        rw [needs_eq done c (Same.refl b) he rfl (fun _ _ => rfl) (hb b List.mem_cons_self) h2 (fun a ha => hb a (List.mem_cons_of_mem _ ha))]
        exact h j hj,
      AllValid.mono he h2 (fun a ha => hb a (List.mem_cons_of_mem _ ha)) h'⟩

/-- Validation (sec-commitbatch, step 1): afterwards every open batch is valid in its view. -/
theorem valAll_spec (done : Nat → V × Nat) (glob : Nat → V) {shown : Nat → Option Nat} (c : Cmp V) :
    ∀ (bs : List (Bat V)) (evs : List (Nat × E V)), (∀ b ∈ bs, BatOk evs b) → ShownOk evs shown → EvsOk c evs →
      let r := valAll done glob shown c bs evs
      (∀ b ∈ r.1, BatOk r.2 b) ∧ EvsOk c r.2 ∧ evs <+: r.2 ∧ Sames bs r.1 ∧ AllValid done shown c r.2 r.1
  | [], evs, _, _, h3 => ⟨by simp [valAll], h3, List.prefix_refl _, trivial, trivial⟩
  | b :: older, evs, h1, h2, h3 => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := valAll_spec done glob (shown := shown) c older evs (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h2 h3
    obtain ⟨b1, b2, b3, b4, b5, _⟩ := foldl_spec done glob (shown := shown) c (valAll done glob shown c older evs).1 (List.range c.n)
      (b, (valAll done glob shown c older evs).2) List.pairwise_lt_range (by simp) ((h1 b List.mem_cons_self).mono a3) (h2.mono a3) a2 a1
    simp only [valAll, valB]
    refine ⟨?_, b2, a3.trans b3, ⟨b4, a4⟩, fun j hj => ?_, a5.mono b3 (h2.mono a3) a1⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact b1
      · exact (a1 x hx).mono b3
    · exact b5 j (.inl (List.mem_range.2 hj))

/-! ## The order of writes -/

/-- The writes to a source are ordered (sec-async-batch-view): a write of an open batch that is not a
  fork is later than the committed one and than those of the earlier open batches. -/
def Ord (done : Nat → V × Nat) : List (Bat V) → Prop
  | [] => True
  | b :: older => (b.fork = false → ∀ s w, b.ws.lookup s = some w → (done s).2 < w.2 ∧
      ∀ a ∈ older, a.fork = false → ∀ w', a.ws.lookup s = some w' → w'.2 < w.2) ∧ Ord done older

omit [Inhabited V] [DecidableEq V] in
theorem Sames.mem : ∀ {l l' : List (Bat V)}, Sames l l' → ∀ b' ∈ l', ∃ b ∈ l, Same b b'
  | [], [], _, b', hb => by simp at hb
  | [], _ :: _, h, _, _ => absurd h id
  | _ :: _, [], h, _, _ => absurd h id
  | a :: l, a' :: l', ⟨h1, h2⟩, b', hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := Sames.mem h2 b' hb
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

omit [Inhabited V] [DecidableEq V] in
theorem Sames.mem' : ∀ {l l' : List (Bat V)}, Sames l l' → ∀ b ∈ l, ∃ b' ∈ l', Same b b'
  | [], [], _, b', hb => by simp at hb
  | [], _ :: _, h, _, _ => absurd h id
  | _ :: _, [], h, _, _ => absurd h id
  | a :: l, a' :: l', ⟨h1, h2⟩, b', hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a', List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := Sames.mem' h2 b' hb
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

omit [Inhabited V] [DecidableEq V] in
theorem Ord.same {done : Nat → V × Nat} : ∀ {l l' : List (Bat V)}, Sames l l' → Ord done l → Ord done l'
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => absurd h id
  | _ :: _, [], h, _ => absurd h id
  | b :: l, b' :: l', ⟨h1, h2⟩, ⟨h3, h4⟩ => by
    refine ⟨fun hf s w hw => ?_, Ord.same h2 h4⟩
    rw [h1.ws] at hw
    obtain ⟨g1, g2⟩ := h3 (h1.fork ▸ hf) s w hw
    refine ⟨g1, fun a ha haf w' hw' => ?_⟩
    obtain ⟨a0, ha0, hs⟩ := h2.mem a ha
    exact g2 a0 ha0 (hs.fork ▸ haf) w' (hs.ws ▸ hw')

/-! ## Commits and merges -/

omit [Inhabited V] [DecidableEq V] in
theorem overlap_false {a b : Bat V} (h : overlap a b = false) {s : Nat} {w : V × Nat} (hw : b.ws.lookup s = some w) :
    a.ws.lookup s = none := by
  simp only [overlap, List.any_eq_false] at h
  have : ∀ l : List (Nat × V × Nat), l.lookup s = some w → (s, w) ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨k, v⟩ := x
      simp only [List.lookup_cons]
      split
      · next hk => simp only [beq_iff_eq] at hk; subst hk; simp only [Option.some.injEq]; rintro rfl; exact List.mem_cons_self
      · exact fun h => List.mem_cons_of_mem _ (ih h)
  have := h _ (this _ hw)
  simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
  exact this

omit [Inhabited V] [DecidableEq V] in
theorem mergeInto_none {b : Bat V} : ∀ {older : List (Bat V)}, mergeInto b older = none → ∀ a ∈ older, a.fork = true ∨ overlap a b = false
  | [], _, _, ha => by simp at ha
  | a :: older, h, x, hx => by
    simp only [mergeInto] at h
    split at h
    · simp at h
    · next hc =>
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hf : x.fork <;> simp_all
      · exact mergeInto_none (by simpa using h) x hx

omit [Inhabited V] [DecidableEq V] in
theorem mergeInto_some {b : Bat V} : ∀ {older bs : List (Bat V)}, mergeInto b older = some bs →
    ∃ m1 a m2, older = m1 ++ a :: m2 ∧ bs = m1 ++ merge b a :: m2 ∧ a.fork = false ∧ overlap a b = true ∧
      ∀ x ∈ m1, x.fork = true ∨ overlap x b = false
  | [], _, h => by simp [mergeInto] at h
  | a :: older, bs, h => by
    simp only [mergeInto] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨[], a, older, rfl, h.symm, hc.1, hc.2, by simp⟩
    · next hc =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨bs', h, rfl⟩ := h
      obtain ⟨m1, a', m2, rfl, rfl, h1, h2, h3⟩ := mergeInto_some h
      refine ⟨a :: m1, a', m2, rfl, rfl, h1, h2, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hf : x.fork <;> simp_all
      · exact h3 x hx

omit [Inhabited V] [DecidableEq V] in
/-- What a step of the commit loop does (sec-commitbatch, steps 4 to 6). -/
theorem next_some {n : Nat} {evs : List (Nat × E V)} : ∀ {bs : List (Bat V)} {r}, next n evs bs = some r →
    ∃ l b older, bs = l ++ b :: older ∧ ready n evs b = true ∧
      ((r = (l ++ older, some b) ∧ mergeInto b older = none) ∨
        ∃ older', r = (l ++ older', none) ∧ mergeInto b older = some older')
  | [], _, h => by simp [next] at h
  | b :: older, r, h => by
    simp only [next] at h
    split at h
    · next r' hr =>
      simp only [Option.some.injEq] at h
      obtain ⟨l, b', older', rfl, h1, h2⟩ := next_some hr
      refine ⟨b :: l, b', older', rfl, h1, ?_⟩
      rcases h2 with ⟨rfl, h2⟩ | ⟨o, rfl, h2⟩
      · exact .inl ⟨h.symm, h2⟩
      · exact .inr ⟨o, h.symm, h2⟩
    · split at h
      · next hr =>
        split at h
        · next bs hm =>
          simp only [Option.some.injEq] at h
          exact ⟨[], b, older, rfl, hr, .inr ⟨bs, h.symm, hm⟩⟩
        · next hm =>
          simp only [Option.some.injEq] at h
          exact ⟨[], b, older, rfl, hr, .inl ⟨h.symm, hm⟩⟩
      · simp at h

theorem AllValid.at {done : Nat → V × Nat} {shown : Nat → Option Nat} {c : Cmp V} {evs : List (Nat × E V)} {b : Bat V}
    {older : List (Bat V)} : ∀ {l : List (Bat V)}, AllValid done shown c evs (l ++ b :: older) →
      ∀ j < c.n, needs done shown c older b evs j = false
  | [], h => h.1
  | _ :: _, h => AllValid.at h.2

omit [Inhabited V] [DecidableEq V] in
theorem Ord.at {done : Nat → V × Nat} {b : Bat V} {older : List (Bat V)} : ∀ {l : List (Bat V)}, Ord done (l ++ b :: older) →
      Ord done (b :: older)
  | [], h => h
  | _ :: _, h => Ord.at h.2

/-- What holds of the states of the machine before validation (sec-commitbatch). -/
structure Pre (c : Cmp V) (S : St V) : Prop where
  evs : EvsOk c S.evs
  shown : ShownOk S.evs S.shown
  curs : ∀ b ∈ S.bs, BatOk S.evs b
  real : ∀ j e, S.shown j = some e → depsOk S.evs e (realK S.done S.evs S.shown c j) = true
  ord : Ord S.done S.bs
  clockB : ∀ b ∈ S.bs, ∀ s w, b.ws.lookup s = some w → w.2 < S.clock
  clockD : ∀ s, (S.done s).2 < S.clock

/-- What holds of every reachable state (sec-async-commit). -/
structure Inv (c : Cmp V) (S : St V) : Prop extends Pre c S where
  valid : AllValid S.done S.shown c S.evs S.bs

theorem validate_inv {c : Cmp V} {S : St V} (h : Pre c S) :
    Inv c (validate c S) ∧ S.evs <+: (validate c S).evs ∧ Sames S.bs (validate c S).bs := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := valAll_spec S.done S.glob (shown := S.shown) c S.bs S.evs h.curs h.shown h.evs
  refine ⟨{ evs := a2, shown := h.shown.mono a3, curs := a1, real := fun j e hj => ?_, ord := h.ord.same a4,
            clockB := fun b hb s w hw => ?_, clockD := h.clockD, valid := a5 }, a3, a4⟩
  · obtain ⟨⟨x, hx⟩, _⟩ := h.shown j e hj
    have : realK S.done (validate c S).evs S.shown c j = realK S.done S.evs S.shown c j := by
      refine keyVals_congr (fun k _ => ?_)
      cases hk : S.shown k with
      | none => rfl
      | some e' => obtain ⟨⟨y, hy⟩, _⟩ := h.shown k e' hk; exact (at_mono a3 hy).1
    show depsOk (validate c S).evs e (realK S.done (validate c S).evs S.shown c j) = true
    rw [this]
    exact (depsOk_mono a3 hx _).trans (h.real j e hj)
  · obtain ⟨b0, hb0, hs⟩ := a4.mem b hb
    exact h.clockB b0 hb0 s w (hs.ws ▸ hw)

omit [Inhabited V] [DecidableEq V] in
theorem lookup_merge (b a : Bat V) (s : Nat) : (merge b a).ws.lookup s = (b.ws.lookup s).or (a.ws.lookup s) := by
  simp only [merge]
  rw [List.lookup_append]

omit [Inhabited V] [DecidableEq V] in
theorem ord_commit {done : Nat → V × Nat} {b : Bat V} {older : List (Bat V)} (hf : b.fork = false)
    (hm : ∀ a ∈ older, a.fork = true ∨ overlap a b = false) :
    ∀ l, Ord done (l ++ b :: older) → Ord (fun s => (b.ws.lookup s).getD (done s)) (l ++ older)
  | [], ⟨h, h'⟩ => by
    suffices ∀ m : List (Bat V), (∀ a ∈ m, a.fork = true ∨ overlap a b = false) → Ord done m →
        Ord (fun s => (b.ws.lookup s).getD (done s)) m from this older hm h'
    intro m hm hm'
    induction m with
    | nil => trivial
    | cons a m ih =>
      refine ⟨fun haf s w hw => ⟨?_, (hm'.1 haf s w hw).2⟩, ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hm'.2⟩
      show ((b.ws.lookup s).getD (done s)).2 < w.2
      cases hb : b.ws.lookup s with
      | none => exact (hm'.1 haf s w hw).1
      | some w' =>
        rcases hm a List.mem_cons_self with x | x
        · rw [haf] at x; simp at x
        · rw [overlap_false x hb] at hw; simp at hw
  | x :: l, ⟨h, h'⟩ => by
    refine ⟨fun hxf s w hw => ?_, ord_commit hf hm l h'⟩
    obtain ⟨h1, h2⟩ := h hxf s w hw
    refine ⟨?_, fun a ha => h2 a ?_⟩
    · show ((b.ws.lookup s).getD (done s)).2 < w.2
      cases hb : b.ws.lookup s with
      | none => exact h1
      | some w' => exact h2 b (by simp) hf w' hb
    · rcases List.mem_append.1 ha with ha | ha <;> simp [ha]

omit [Inhabited V] [DecidableEq V] in
theorem ord_merge {done : Nat → V × Nat} {b a : Bat V} {m1 m2 : List (Bat V)} (hf : b.fork = false) (haf : a.fork = false)
    (hm : ∀ x ∈ m1, x.fork = true ∨ overlap x b = false) :
    ∀ l, Ord done (l ++ b :: (m1 ++ a :: m2)) → Ord done (l ++ (m1 ++ merge b a :: m2))
  | [], ⟨h, h'⟩ => by
    have key : ∀ m : List (Bat V), (∀ x ∈ m, x.fork = true ∨ overlap x b = false) → Ord done (m ++ a :: m2) →
        Ord done (m ++ merge b a :: m2) := by
      intro m
      induction m with
      | nil =>
        rintro - ⟨g1, g2⟩
        refine ⟨fun _ s w hw => ?_, g2⟩
        rw [lookup_merge] at hw
        cases hb : b.ws.lookup s with
        | none =>
          rw [hb, Option.none_or] at hw
          exact g1 haf s w hw
        | some w' =>
          rw [hb, Option.some_or, Option.some.injEq] at hw
          subst hw
          obtain ⟨q1, q2⟩ := h hf s w' hb
          exact ⟨q1, fun x hx => q2 x (by simp [hx])⟩
      | cons x m ih =>
        rintro hm ⟨g1, g2⟩
        refine ⟨fun hxf s w hw => ?_, ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) g2⟩
        obtain ⟨q1, q2⟩ := g1 hxf s w hw
        refine ⟨q1, fun y hy hyf w' hw' => ?_⟩
        have hbn : b.ws.lookup s = none := by
          rcases hm x List.mem_cons_self with hx | hx
          · rw [hxf] at hx; simp at hx
          · cases hb : b.ws.lookup s with
            | none => rfl
            | some w2 => rw [overlap_false hx hb] at hw; simp at hw
        rcases List.mem_append.1 hy with hy | hy
        · exact q2 y (by simp [hy]) hyf w' hw'
        · rcases List.mem_cons.1 hy with rfl | hy
          · rw [lookup_merge, hbn, Option.none_or] at hw'
            exact q2 a (by simp) haf w' hw'
          · exact q2 y (by simp [hy]) hyf w' hw'
    exact key m1 hm h'
  | x :: l, ⟨h, h'⟩ => by
    refine ⟨fun hxf s w hw => ?_, ord_merge hf haf hm l h'⟩
    obtain ⟨h1, h2⟩ := h hxf s w hw
    refine ⟨h1, fun y hy hyf w' hw' => ?_⟩
    have hy : y ∈ l ++ (m1 ++ merge b a :: m2) := hy
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | hy | rfl | hy
    · exact h2 y (by simp [hy]) hyf w' hw'
    · exact h2 y (by simp [hy]) hyf w' hw'
    · rw [lookup_merge] at hw'
      cases hb : b.ws.lookup s with
      | none => rw [hb, Option.none_or] at hw'; exact h2 a (by simp) haf w' hw'
      | some w2 =>
        rw [hb, Option.some_or, Option.some.injEq] at hw'
        exact hw' ▸ h2 b (by simp) hf w2 hb
    · exact h2 y (by simp [hy]) hyf w' hw'

omit [DecidableEq V] [Inhabited V] in
theorem ready_iff {n : Nat} {evs : List (Nat × E V)} {b : Bat V} :
    ready n evs b = true ↔ b.fork = false ∧ ∀ j < n, ∀ e, b.cur j = some e → finished evs e = true := by
  simp only [ready, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range]
  refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun _ => ?_
  cases b.cur j <;> simp

omit [DecidableEq V] [Inhabited V] in
/-- A batch that overlaps no earlier open batch commits exactly the values of its view
  (sec-async-batch-view, sec-commitbatch step 6). -/
theorem viewSrc_alone (done : Nat → V × Nat) {older : List (Bat V)} {b : Bat V}
    (hm : ∀ a ∈ older, a.fork = true ∨ overlap a b = false) :
    viewSrc done older b = (fun s => ((b.ws.lookup s).getD (done s)).1) ∧
      ownSrc done b = (fun s => ((b.ws.lookup s).getD (done s)).1) ∧ included older b = [] := by
  have : included older b = [] := by
    simp only [included, List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_true]
    intro a ha hf
    rcases hm a ha with x | x
    · rw [hf] at x; simp at x
    · exact x
  refine ⟨?_, ?_, this⟩ <;> funext s
  · simp only [viewSrc, this, List.findSome?_nil]
    cases b.ws.lookup s <;> rfl
  · simp only [ownSrc]
    cases b.ws.lookup s <;> rfl

/-- One step of the commit loop (sec-commitbatch, steps 5 and 6) keeps the invariants: in particular the
  dependencies of the evaluations of a batch have the values that it commits. -/
theorem commit_pre {c : Cmp V} {S : St V} (h : Inv c S) {r} (hr : next c.n S.evs S.bs = some r) :
    Pre c (commit S r.1 r.2) := by
  obtain ⟨l, b, older, hbs, hrd, hcase⟩ := next_some hr
  obtain ⟨hbf, hfin⟩ := ready_iff.1 hrd
  have hbm : b ∈ S.bs := by rw [hbs]; simp
  have hord := h.ord
  rw [hbs] at hord
  have hval := h.valid
  rw [hbs] at hval
  rcases hcase with ⟨rfl, hm⟩ | ⟨older', rfl, hm⟩
  · have hm := mergeInto_none hm
    obtain ⟨hv, ho, hinc⟩ := viewSrc_alone S.done hm
    have hsub : ∀ x ∈ l ++ older, x ∈ S.bs := by
      intro x hx; rw [hbs]; rcases List.mem_append.1 hx with hx | hx <;> simp [hx]
    have hbo := h.curs b hbm
    have hcl : ∀ k < c.n, ∀ e, b.cur k = some e → b.last k = some e := fun k hk e hke => hbo.fin k e hke (hfin k hk e hke)
    have hout : ∀ k, ((b.cur k).or (S.shown k)).bind (outAt S.evs) = asyOwn S.evs S.shown b k := by
      intro k
      simp only [asyOwn]
      cases hk : b.cur k with
      | none => simp [hbo.none k hk]
      | some e =>
        obtain ⟨x, hx⟩ := hbo.cur k e hk
        simp [hcl k (h.evs e k x hx).2 e hk]
    have hinc' : ∀ k, asyOut S.evs S.shown older b k = asyOwn S.evs S.shown b k := by
      intro k; simp only [asyOut, asyOwn, hinc, List.findSome?_nil]
    refine { evs := h.evs, shown := ?_, curs := fun x hx => h.curs x (hsub x hx), real := ?_, ord := ord_commit hbf hm l hord,
             clockB := fun x hx => h.clockB x (hsub x hx), clockD := fun s => ?_ }
    · intro j e hj
      simp only [commit, Option.or_eq_some_iff] at hj
      rcases hj with hj | ⟨_, hj⟩
      · obtain ⟨x, hx⟩ := hbo.cur j e hj
        exact ⟨⟨x, hx⟩, hfin j (h.evs e j x hx).2 e hj⟩
      · exact h.shown j e hj
    · intro j e hj
      have hr : realK (fun s => (b.ws.lookup s).getD (S.done s)) S.evs (fun j => (b.cur j).or (S.shown j)) c j =
          ownK S.done S.evs S.shown c b j := by
        simp only [realK, ownK, ho]
        exact keyVals_congr (fun k _ => hout k)
      show depsOk S.evs e (realK (fun s => (b.ws.lookup s).getD (S.done s)) S.evs (fun j => (b.cur j).or (S.shown j)) c j) = true
      rw [hr]
      simp only [commit, Option.or_eq_some_iff] at hj
      have hx : ∃ x, S.evs[e]? = some (j, x) := by
        rcases hj with hj | ⟨_, hj⟩
        · exact hbo.cur j e hj
        · exact (h.shown j e hj).1
      obtain ⟨x, hx⟩ := hx
      have hjn := (h.evs e j x hx).2
      have hn := hval.at j hjn
      simp only [needs, used, hinc, List.findSome?_nil, Option.or_none] at hn
      rcases hj with hj | ⟨hj0, hj⟩
      · simp only [hj, Bool.not_eq_false'] at hn
        have : viewK S.done S.evs S.shown c older b j = ownK S.done S.evs S.shown c b j := by
          simp only [viewK, ownK, hv, ho]
          exact keyVals_congr (fun k _ => hinc' k)
        rwa [this] at hn
      · simpa only [hj0, hj, Bool.not_eq_false'] using hn
    · simp only [commit]
      cases hb : b.ws.lookup s with
      | none => simpa using h.clockD s
      | some w => simpa using h.clockB b hbm s w hb
  · obtain ⟨m1, a, m2, rfl, rfl, haf, _, hm1⟩ := mergeInto_some hm
    have ham : a ∈ S.bs := by rw [hbs]; simp
    have hmem : ∀ x ∈ l ++ (m1 ++ merge b a :: m2), x = merge b a ∨ x ∈ S.bs := by
      intro x hx
      rw [hbs]
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with hx | hx | hx | hx <;> simp [hx]
    refine { evs := h.evs, shown := h.shown, curs := fun x hx => ?_, real := h.real, ord := ord_merge hbf haf hm1 l hord,
             clockB := fun x hx s w hw => ?_, clockD := h.clockD }
    · rcases hmem x hx with rfl | hx
      · have hb := h.curs b hbm
        have ha := h.curs a ham
        refine ⟨fun j e hj => ?_, fun j e hj => ?_, fun j hj => ?_, fun j e hj hf => ?_⟩
        · simp only [merge, Option.or_eq_some_iff] at hj
          rcases hj with hj | ⟨_, hj⟩
          · exact hb.cur j e hj
          · exact ha.cur j e hj
        · simp only [merge, Option.or_eq_some_iff] at hj
          rcases hj with hj | ⟨_, hj⟩
          · exact hb.last j e hj
          · exact ha.last j e hj
        · simp only [merge, Option.or_eq_none_iff] at hj
          simp [merge, hb.none j hj.1, ha.none j hj.2]
        · simp only [merge, Option.or_eq_some_iff] at hj ⊢
          rcases hj with hj | ⟨hj0, hj⟩
          · exact .inl (hb.fin j e hj hf)
          · exact .inr ⟨hb.none j hj0, ha.fin j e hj hf⟩
      · exact h.curs x hx
    · rcases hmem x hx with rfl | hx
      · rw [lookup_merge, Option.or_eq_some_iff] at hw
        rcases hw with hw | ⟨_, hw⟩
        · exact h.clockB b hbm s w hw
        · exact h.clockB a ham s w hw
      · exact h.clockB x hx s w hw

theorem settle_inv {c : Cmp V} : ∀ (k : Nat) {S : St V}, Inv c S → Inv c (settle c k S) ∧ S.evs <+: (settle c k S).evs
  | 0, _, h => ⟨h, List.prefix_refl _⟩
  | k + 1, S, h => by
    simp only [settle]
    split
    · exact ⟨h, List.prefix_refl _⟩
    · next r hr =>
      obtain ⟨h1, h2, _⟩ := validate_inv (commit_pre h hr)
      obtain ⟨h3, h4⟩ := settle_inv k h1
      refine ⟨h3, List.IsPrefix.trans ?_ h4⟩
      have : (commit S r.1 r.2).evs = S.evs := by cases r.2 <;> rfl
      rwa [this] at h2

theorem flush_inv {c : Cmp V} {S : St V} (h : Pre c S) : Inv c (flush c S) ∧ S.evs <+: (flush c S).evs := by
  obtain ⟨h1, h2, _⟩ := validate_inv h
  obtain ⟨h3, h4⟩ := settle_inv S.bs.length h1
  exact ⟨h3, h2.trans h4⟩

/-! ## Inputs -/

omit [Inhabited V] [DecidableEq V] in
theorem stamp_lookup {t : Nat} {ws : List (Nat × V)} {s : Nat} {w : V × Nat} (h : (stamp t ws).lookup s = some w) : w.2 = t := by
  simp only [stamp] at h
  generalize ws.reverse = l at h
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [← h]
    · exact ih h

omit [Inhabited V] [DecidableEq V] in
theorem batOk_new (evs : List (Nat × E V)) (b : Bat V) (h1 : b.cur = fun _ => none) (h2 : b.last = fun _ => none) : BatOk evs b :=
  ⟨fun j e h => by simp [h1] at h, fun j e h => by simp [h2] at h, fun j _ => by simp [h2], fun j e h => by simp [h1] at h⟩

omit [Inhabited V] [DecidableEq V] in
theorem same_record (b : Bat V) (j e : Nat) (x : E V) : Same b (b.record j e x) := ⟨rfl, rfl, rfl, rfl⟩

omit [Inhabited V] [DecidableEq V] in
theorem sames_map (f : Bat V → Bat V) (hf : ∀ b, Same b (f b)) : ∀ l : List (Bat V), Sames l (l.map f)
  | [] => trivial
  | b :: l => ⟨hf b, sames_map f hf l⟩

theorem apply_pre {c : Cmp V} {S : St V} (h : Inv c S) (op : Op V) : Pre c (apply c S op) := by
  have hnew : ∀ (b : Bat V) (g : Nat → V), BatOk S.evs b → (∀ s w, b.ws.lookup s = some w → w.2 = S.clock) →
      Pre c { S with bs := b :: S.bs, glob := g, clock := S.clock + 1 } := by
    intro b g hb hw
    refine { evs := h.evs, shown := h.shown, curs := fun x hx => ?_, real := h.real, ord := ⟨fun _ s w hs => ?_, h.ord⟩,
             clockB := fun x hx s w hs => ?_, clockD := fun s => Nat.lt_succ_of_lt (h.clockD s) }
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact h.curs x hx
    · rw [hw s w hs]
      exact ⟨h.clockD s, fun a ha _ w' hw' => h.clockB a ha s w' hw'⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [hw s w hs]; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.clockB x hx s w hs)
  cases op with
  | update ws => exact hnew _ _ (batOk_new _ _ rfl rfl) (fun s w hs => stamp_lookup hs)
  | fork ws => exact hnew _ S.glob (batOk_new _ _ rfl rfl) (fun s w hs => stamp_lookup hs)
  | discard id =>
    have hsub : ∀ x ∈ S.bs.filter (fun b => !(b.fork && b.ids == [id])), x ∈ S.bs := fun x hx => (List.mem_filter.1 hx).1
    refine { evs := h.evs, shown := h.shown, curs := fun x hx => h.curs x (hsub x hx), real := h.real, ord := ?_,
             clockB := fun x hx => h.clockB x (hsub x hx), clockD := h.clockD }
    have ho := h.ord
    simp only [apply]
    generalize S.bs = bs at ho
    induction bs with
    | nil => trivial
    | cons b bs ih =>
      rw [List.filter_cons]
      split
      · exact ⟨fun hf s w hw => ⟨(ho.1 hf s w hw).1, fun a ha => (ho.1 hf s w hw).2 a (List.mem_filter.1 ha).1⟩, ih ho.2⟩
      · exact ih ho.2
  | resume e th inp =>
    simp only [apply]
    split
    · next j x hx =>
      have hlt := (List.getElem?_eq_some_iff.1 hx).1
      have hget : ∀ i, i ≠ e → (S.evs.set e (j, resume (worldAt S c j e S.bs) th inp x))[i]? = S.evs[i]? :=
        fun i hi => List.getElem?_set_ne (Ne.symm hi)
      have hdev : ∀ bs, (worldAt S c j e bs).dev = c.dev := by
        intro bs
        induction bs with
        | nil => rfl
        | cons b bs ih => simp only [worldAt]; split; rfl; exact ih
      have hdone := resume_done (worldAt S c j e S.bs) th inp (e := x)
      have hrun : Runs c.dev (c.prog j) (resume (worldAt S c j e S.bs) th inp x) := .resume _ _ _ (hdev _) (h.evs _ _ _ hx).1
      generalize resume (worldAt S c j e S.bs) th inp x = x' at hget hdone hrun
      have hself : (S.evs.set e (j, x'))[e]? = some (j, x') := List.getElem?_set_self hlt
      have hcur : ∀ (i e' : Nat), (∃ y, S.evs[e']? = some (i, y)) → ∃ y, (S.evs.set e (j, x'))[e']? = some (i, y) := by
        rintro i e' ⟨y, hy⟩
        by_cases he : e' = e
        · subst he
          rw [hx] at hy
          simp only [Option.some.injEq, Prod.mk.injEq] at hy
          exact ⟨_, by rw [hself, hy.1]⟩
        · exact ⟨y, by rw [hget _ he]; exact hy⟩
      have hkeep : ∀ e', finished S.evs e' = true → finished (S.evs.set e (j, x')) e' = true ∧
          outAt (S.evs.set e (j, x')) e' = outAt S.evs e' ∧ ∀ σ, depsOk (S.evs.set e (j, x')) e' σ = depsOk S.evs e' σ := by
        intro e' hf
        by_cases he : e' = e
        · subst he
          simp only [finished, hx] at hf
          obtain ⟨h4, h5⟩ := hdone hf
          simp only [finished, outAt, depsOk, hself, hx, Option.bind_some, h4, h5]
          exact ⟨hf, trivial, fun _ => trivial⟩
        · simp only [finished, outAt, depsOk, hget _ he] at hf ⊢
          exact ⟨hf, trivial, fun _ => trivial⟩
      have hmem : ∀ b' ∈ S.bs.map (·.record j e x'), ∃ b ∈ S.bs, b' = b.record j e x' := by
        intro b' hb'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
        exact ⟨b, hb, rfl⟩
      refine { evs := ?_, shown := fun i e' hi => ?_, curs := fun b' hb' => ?_, real := fun i e' hi => ?_,
               ord := h.ord.same (sames_map _ (fun b => same_record b j e x') _)
               clockB := fun b' hb' => ?_, clockD := h.clockD }
      · intro e' i y hy
        by_cases he : e' = e
        · subst he
          rw [hself] at hy
          simp only [Option.some.injEq, Prod.mk.injEq] at hy
          obtain ⟨rfl, rfl⟩ := hy
          exact ⟨hrun, (h.evs _ _ _ hx).2⟩
        · rw [hget _ he] at hy
          exact h.evs _ _ _ hy
      · obtain ⟨h1, h2⟩ := h.shown i e' hi
        exact ⟨hcur _ _ h1, (hkeep e' h2).1⟩
      · obtain ⟨b, hb, rfl⟩ := hmem b' hb'
        have hbo := h.curs b hb
        refine ⟨fun i e' hi => hcur _ _ (hbo.cur i e' hi), fun i e' hi => ?_, fun i hi => ?_, fun i e' hi hf => ?_⟩
        · have old : b.last i = some e' → (∃ y, (S.evs.set e (j, x'))[e']? = some (i, y)) ∧ finished (S.evs.set e (j, x')) e' = true :=
            fun hi => let ⟨h1, h2⟩ := hbo.last i e' hi; ⟨hcur _ _ h1, (hkeep e' h2).1⟩
          simp only [Bat.record] at hi
          split at hi
          · next hc =>
            simp only [put] at hi
            split at hi
            · next hij => subst hij; cases hi; exact ⟨⟨x', hself⟩, by simpa [finished, hself] using hc.1⟩
            · exact old hi
          · exact old hi
        · have hi' : b.cur i = none := hi
          simp only [Bat.record]
          split
          · next hc =>
            have : i ≠ j := by rintro rfl; rw [hi'] at hc; simp at hc
            simp only [put, this, ↓reduceIte]
            exact hbo.none i hi'
          · exact hbo.none i hi'
        · have hi' : b.cur i = some e' := hi
          by_cases he : e' = e
          · subst he
            obtain ⟨y, hy⟩ := hbo.cur i e' hi'
            rw [hx, Option.some.injEq, Prod.mk.injEq] at hy
            obtain ⟨rfl, _⟩ := hy
            simp only [finished, hself] at hf
            simp only [Bat.record, hf, hi', and_self, ↓reduceIte, put]
          · have h1 : b.last i = some e' := by
              refine hbo.fin i e' hi' ?_
              simpa only [finished, hget _ he] using hf
            simp only [Bat.record]
            split
            · next hc =>
              have : i ≠ j := by
                rintro rfl
                rw [hi', Option.some.injEq] at hc
                exact he hc.2
              simp only [put, this, ↓reduceIte]
              exact h1
            · exact h1
      · obtain ⟨_, h2⟩ := h.shown i e' hi
        have : realK S.done (S.evs.set e (j, x')) S.shown c i = realK S.done S.evs S.shown c i := by
          refine keyVals_congr (fun k _ => ?_)
          cases hk : S.shown k with
          | none => rfl
          | some e2 => exact (hkeep e2 (h.shown k e2 hk).2).2.1
        show depsOk (S.evs.set e (j, x')) e' (realK S.done (S.evs.set e (j, x')) S.shown c i) = true
        rw [this, (hkeep e' h2).2.2]
        exact h.real i e' hi
      · obtain ⟨b, hb, rfl⟩ := hmem b' hb'
        exact h.clockB b hb
    · exact h.toPre

theorem blank_pre (c : Cmp V) : Pre c (blank c) where
  evs := by intro e j x hx; simp [blank] at hx
  shown := by intro j e hj; simp [blank] at hj
  curs := by intro b hb; simp only [blank, List.mem_singleton] at hb; subst hb; exact batOk_new _ _ rfl rfl
  real := by intro j e hj; simp [blank] at hj
  ord := ⟨fun _ s w hw => by simp at hw, trivial⟩
  clockB := by intro b hb s w hw; simp only [blank, List.mem_singleton] at hb; subst hb; simp at hw
  clockD := by intro s; simp [blank]

/-- The invariants hold in every reachable state (sec-async-commit). -/
theorem reach_inv {c : Cmp V} {S : St V} (h : Reach c S) : Inv c S := by
  induction h with
  | mount => exact (flush_inv (blank_pre c)).1
  | step op _ ih => exact (flush_inv (apply_pre ih op)).1

theorem later_reach {c : Cmp V} {S S' : St V} (h : Reach c S) (hl : Later c S S') : Reach c S' := by
  induction hl with
  | refl => exact h
  | step op _ ih => exact .step op ih

end SvelteAsync.Full.Pkg08Async04
