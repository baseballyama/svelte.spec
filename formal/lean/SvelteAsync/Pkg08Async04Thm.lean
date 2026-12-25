/-
  Annex D.9 (SvelteAsync), work package 08-async-04: a change of a dependency, also of one read after an
  await, evaluates an async derived again, and readers have the new value once the batch of the change
  is committed (async.derived.rerun, async.expr.context-restored); a change of state that is read only
  in async functions after their awaits evaluates nothing (async.expr.function-not-restored); and an
  error of an evaluation reaches the boundary (async.abort.after-await). All for every component,
  every list of inputs and every order of settlement.
-/
import SvelteAsync.Pkg08Async04Inv

namespace SvelteAsync.Full.Pkg08Async04

open SvelteReactivity (Sig Graph trueVal)
open SvelteAsync (Rid)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The commit loop ends -/

omit [DecidableEq V] [Inhabited V] in
theorem next_none {n : Nat} {evs : List (Nat × E V)} : ∀ {bs : List (Bat V)}, next n evs bs = none → ∀ b ∈ bs, ready n evs b = false
  | [], _, _, hb => by simp at hb
  | b :: older, h, x, hx => by
    simp only [next] at h
    split at h
    · simp at h
    · next ho =>
      split at h
      · split at h <;> simp at h
      · next hr =>
        rcases List.mem_cons.1 hx with rfl | hx
        · simpa using hr
        · exact next_none ho x hx

omit [DecidableEq V] [Inhabited V] in
theorem next_len {n : Nat} {evs : List (Nat × E V)} {bs : List (Bat V)} {r} (h : next n evs bs = some r) :
    r.1.length < bs.length := by
  obtain ⟨l, b, older, rfl, _, h'⟩ := next_some h
  rcases h' with ⟨rfl, _⟩ | ⟨o, rfl, h'⟩
  · simp
  · obtain ⟨m1, a, m2, rfl, rfl, _⟩ := mergeInto_some h'
    simp only [List.length_append, List.length_cons]
    omega

omit [DecidableEq V] [Inhabited V] in
theorem Sames.len : ∀ {l l' : List (Bat V)}, Sames l l' → l'.length = l.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [Sames.len h]

theorem settle_next {c : Cmp V} : ∀ (k : Nat) {S : St V}, Inv c S → S.bs.length ≤ k → next c.n (settle c k S).evs (settle c k S).bs = none
  | 0, S, _, hk => by
    have : S.bs = [] := List.length_eq_zero_iff.1 (by omega)
    simp [settle, this, next]
  | k + 1, S, h, hk => by
    simp only [settle]
    split
    · next hn => exact hn
    · next r hr =>
      obtain ⟨h1, _, h2⟩ := validate_inv (commit_pre h hr)
      refine settle_next k h1 ?_
      have := next_len hr
      rw [h2.len]
      have : (commit S r.1 r.2).bs = r.1 := by cases r.2 <;> rfl
      rw [this]; omega

/-- **Nothing waits without a reason** (sec-commitbatch): after every input, each open batch that is not
  a fork has an evaluation that has not finished, so a batch is committed, or merged into an earlier
  one, by the input that ends its last evaluation. -/
theorem open_pending {c : Cmp V} {S : St V} (h : Reach c S) {b : Bat V} (hb : b ∈ S.bs) (hf : b.fork = false) :
    ∃ j < c.n, ∃ e x, b.cur j = some e ∧ S.evs[e]? = some (j, x) ∧ x.out = none := by
  have hn : next c.n S.evs S.bs = none := by
    have : ∀ {S0 : St V}, Pre c S0 → next c.n (flush c S0).evs (flush c S0).bs = none := by
      intro S0 h0
      obtain ⟨h1, _, h2⟩ := validate_inv h0
      exact settle_next _ h1 (by rw [h2.len]; exact Nat.le_refl _)
    cases h with
    | mount => exact this (blank_pre c)
    | step op h => exact this (apply_pre (reach_inv h) op)
  have hr := next_none hn b hb
  rw [← Bool.not_eq_true, ready_iff] at hr
  simp only [hf, true_and, Classical.not_forall] at hr
  obtain ⟨j, hj, e, he, hfin⟩ := hr
  obtain ⟨x, hx⟩ := ((reach_inv h).curs b hb).cur j e he
  refine ⟨j, hj, e, x, he, hx, ?_⟩
  cases ho : x.out with
  | none => rfl
  | some r => exact absurd (finished_iff.2 ⟨_, hx, by simp [ho]⟩) hfin

/-! ## Values -/

omit [DecidableEq V] [Inhabited V] in
theorem used_cases {older : List (Bat V)} {b : Bat V} {j e : Nat} (h : used older b j = some e) :
    b.cur j = some e ∨ (b.cur j = none ∧ ∃ a ∈ included older b, a ∈ older ∧ a.cur j = some e) := by
  simp only [used, Option.or_eq_some_iff] at h
  rcases h with h | ⟨h1, h⟩
  · exact .inl h
  · exact .inr ⟨h1, included_cur h⟩

/-- **An open batch is always evaluated in its current view** (async.derived.rerun,
  async.expr.context-restored): in every reachable state, for every open batch and every async signal
  `j`, one of these holds. The batch uses an evaluation of `j` (its own, or that of an included earlier
  batch), and all dependencies that this evaluation has recorded so far, before and after its awaits,
  sources, deriveds and async deriveds, have the values of the view of the batch. Or it uses none,
  and all dependencies of the committed evaluation have the values that the changes of the batch
  leave. An evaluation that read another value is therefore no longer the current one. -/
theorem open_valid {c : Cmp V} {S : St V} (h : Reach c S) {l older : List (Bat V)} {b : Bat V} (hbs : S.bs = l ++ b :: older)
    {j : Nat} (hj : j < c.n) :
    (∃ e x, used older b j = some e ∧ S.evs[e]? = some (j, x) ∧ ∀ d ∈ x.deps, viewK S.done S.evs S.shown c older b j d.1 = d.2) ∨
    (used older b j = none ∧ ∀ e, S.shown j = some e →
      ∃ x, S.evs[e]? = some (j, x) ∧ ∀ d ∈ x.deps, ownK S.done S.evs S.shown c b j d.1 = d.2) := by
  have hi := reach_inv h
  have hv := hi.valid
  rw [hbs] at hv
  have hn := hv.at j hj
  simp only [needs] at hn
  cases hu : used older b j with
  | some e =>
    rw [hu] at hn
    simp only [Bool.not_eq_false'] at hn
    obtain ⟨y, hy, hd⟩ := depsOk_iff.1 hn
    obtain ⟨x, hx⟩ := used_ok (hi.curs b (by rw [hbs]; simp)).cur (fun a ha => hi.curs a (by rw [hbs]; simp [ha])) hu
    rw [hx, Option.some.injEq] at hy
    subst hy
    exact .inl ⟨e, x, rfl, hx, hd⟩
  | none =>
    refine .inr ⟨rfl, fun e he => ?_⟩
    rw [hu, he] at hn
    simp only [Bool.not_eq_false'] at hn
    obtain ⟨y, hy, hd⟩ := depsOk_iff.1 hn
    obtain ⟨⟨x, hx⟩, _⟩ := hi.shown j e he
    rw [hx, Option.some.injEq] at hy
    subst hy
    exact ⟨x, hx, hd⟩

/-- **A new value of an async derived evaluates its dependents again** (async.derived.rerun, for a
  dependency that is an async derived): in every reachable state, let the committed evaluation `e` of
  async signal `j` have read, before or after an await, the value `v0` of the async derived `k`
  declared before it, and let `k` have another value in the open batch `b`, since an evaluation of `k`
  in `b` has finished. Then `b` uses another evaluation of `j`, all of whose dependencies have the
  values of the view of `b`. -/
theorem async_dependency {c : Cmp V} {S : St V} (h : Reach c S) {l older : List (Bat V)} {b : Bat V} (hbs : S.bs = l ++ b :: older)
    {j k e : Nat} {x : E V} {v0 : V} (he : S.shown j = some e) (hx : S.evs[e]? = some (j, x)) (hd : (.asy k, v0) ∈ x.deps)
    (hkj : k < j) {ek : Nat} (hl : b.last k = some ek) (hne : okVal (outAt S.evs ek) ≠ v0) :
    ∃ e' x', e' ≠ e ∧ used older b j = some e' ∧ S.evs[e']? = some (j, x') ∧
      ∀ d ∈ x'.deps, viewK S.done S.evs S.shown c older b j d.1 = d.2 := by
  have hj := ((reach_inv h).evs e j x hx).2
  rcases open_valid h hbs hj with ⟨e', x', h1, h2, h3⟩ | ⟨_, h2⟩
  · refine ⟨e', x', ?_, h1, h2, h3⟩
    rintro rfl
    rw [hx, Option.some.injEq, Prod.mk.injEq] at h2
    have := h3 _ (h2.2 ▸ hd)
    simp only [viewK, keyVals, hkj, ↓reduceIte, asyOut, hl] at this
    exact hne this
  · obtain ⟨y, h3, h4⟩ := h2 e he
    rw [hx, Option.some.injEq, Prod.mk.injEq] at h3
    have := h4 _ (h3.2 ▸ hd)
    simp only [ownK, keyVals, hkj, ↓reduceIte, asyOwn, hl] at this
    exact absurd this hne

omit [DecidableEq V] in
/-- The committed values that the code of `j` reads are those that readers see (sec-async-commit). -/
theorem realK_real (c : Cmp V) (S : St V) {j : Nat} : ∀ {k : Key}, (∀ i, k = .asy i → i < j) →
    realK S.done S.evs S.shown c j k = real c S k
  | .sig s, _ => rfl
  | .asy i, h => by simp only [realK, keyVals, h i rfl, ↓reduceIte, real, shownOut]

/-- **The committed value of an async signal** (async.derived.rerun): in every reachable state it is the
  outcome of a finished evaluation of its code, all of whose dependencies, also the async deriveds
  that it has read, have the committed values. -/
theorem shown_current {c : Cmp V} {S : St V} (h : Reach c S) {j e : Nat} (he : S.shown j = some e) :
    ∃ x, S.evs[e]? = some (j, x) ∧ Runs c.dev (c.prog j) x ∧ x.out.isSome = true ∧
      ∀ d ∈ x.deps, realK S.done S.evs S.shown c j d.1 = d.2 := by
  have hi := reach_inv h
  obtain ⟨⟨x, hx⟩, h2⟩ := hi.shown j e he
  obtain ⟨y, hy, hd⟩ := depsOk_iff.1 (hi.real j e he)
  obtain ⟨z, hz, hf⟩ := finished_iff.1 h2
  rw [hx, Option.some.injEq] at hy hz
  subst hy
  subst hz
  exact ⟨x, hx, (hi.evs e j x hx).1, hf, hd⟩

/-- **What readers see** (async.derived.rerun): when the component shows its content, every template
  expression has the value that it computes from the committed values of the sources and, for each
  async signal, the value that its code returned in an evaluation (`Walk`) whose dependencies all have
  the committed values. -/
theorem readers_current {c : Cmp V} {S : St V} (h : Reach c S) {l : List V} (hd : dom c S = some (.ok l)) :
    l = c.tags.map (·.eval (real c S)) ∧ ∀ j < c.n, ∃ e x v, S.shown j = some e ∧ S.evs[e]? = some (j, x) ∧
      real c S (.asy j) = v ∧ (∃ cs, Walk (c.prog j) x.tr cs ∧ cs[0]? = some (.ret v)) ∧ ∀ d ∈ x.deps, realK S.done S.evs S.shown c j d.1 = d.2 := by
  simp only [dom] at hd
  split at hd
  · next hall =>
    split at hd
    · simp at hd
    · next hno =>
      simp only [Option.some.injEq, Except.ok.injEq] at hd
      refine ⟨hd.symm, fun j hj => ?_⟩
      have h1 := List.all_eq_true.1 hall j (List.mem_range.2 hj)
      have h2 := List.findSome?_eq_none_iff.1 hno j (List.mem_range.2 hj)
      cases hs : S.shown j with
      | none => simp [shownOut, hs] at h1
      | some e =>
        obtain ⟨x, hx, hr, ho, hdeps⟩ := shown_current h hs
        have hso : shownOut S j = x.out := by simp [shownOut, outAt, hs, hx]
        rw [hso] at h2
        cases hxo : x.out with
        | none => rw [hxo] at ho; simp at ho
        | some r =>
          cases r with
          | error r => rw [hxo] at h2; simp at h2
          | ok v => exact ⟨e, x, v, rfl, hx, by simp [real, okVal, hso, hxo], runs_value hr hxo, hdeps⟩
  · simp at hd

/-- **An error of an evaluation is an error of the content** (async.abort.after-await: the error is
  handled like any other error of the expression, async.error.boundary): when a committed evaluation
  has the error `r`, whatever threw it, the component shows no content, and the boundary receives the
  error of an async signal. -/
theorem error_shown {c : Cmp V} {S : St V} (h : Reach c S) {j e : Nat} {x : E V} {r : String} (he : S.shown j = some e)
    (hx : S.evs[e]? = some (j, x)) (ho : x.out = some (.error r))
    (hall : ∀ i < c.n, S.shown i ≠ none) :
    ∃ i < c.n, ∃ e' x' r', S.shown i = some e' ∧ S.evs[e']? = some (i, x') ∧ x'.out = some (.error r') ∧
      dom c S = some (.error r') := by
  have hjn := ((reach_inv h).evs e j x hx).2
  have h1 : (List.range c.n).all (fun j => (shownOut S j).isSome) = true := by
    rw [List.all_eq_true]
    intro i hi
    cases hs : S.shown i with
    | none => exact absurd hs (hall i (List.mem_range.1 hi))
    | some e' =>
      obtain ⟨y, hy, _, hyo, _⟩ := shown_current h hs
      simpa [shownOut, outAt, hs, hy] using hyo
  simp only [dom, h1, ↓reduceIte]
  split
  · next r' hr =>
    obtain ⟨i, hi, hr⟩ := List.exists_of_findSome?_eq_some hr
    split at hr
    · next r2 hr2 =>
      simp only [Option.some.injEq] at hr
      subst hr
      cases hs : S.shown i with
      | none => simp [shownOut, hs] at hr2
      | some e' =>
        obtain ⟨y, hy, _⟩ := shown_current h hs
        simp only [shownOut, outAt, hs, Option.bind_some, hy] at hr2
        exact ⟨i, List.mem_range.1 hi, e', y, r2, hs, hy, hr2, rfl⟩
    · simp at hr
  · next hno =>
    have := List.findSome?_eq_none_iff.1 hno j (List.mem_range.2 hjn)
    simp [shownOut, outAt, he, hx, ho] at this

/-! ## A change of a dependency -/

theorem valB_id (done : Nat → V × Nat) (glob : Nat → V) (shown : Nat → Option Nat) (c : Cmp V) (older : List (Bat V))
    (b : Bat V) (evs : List (Nat × E V)) : ∀ (l : List Nat), (∀ j ∈ l, needs done shown c older b evs j = false) →
      l.foldl (valJ done glob shown c older) (b, evs) = (b, evs)
  | [], _ => rfl
  | j :: l, h => by
    rw [List.foldl_cons]
    have : valJ done glob shown c older (b, evs) j = (b, evs) := by
      simp only [valJ, h j List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    rw [this]
    exact valB_id done glob shown c older b evs l (fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- Validation changes nothing when every open batch is valid (sec-commitbatch, step 1). -/
theorem valAll_id (done : Nat → V × Nat) (glob : Nat → V) (shown : Nat → Option Nat) (c : Cmp V) (evs : List (Nat × E V)) :
    ∀ (bs : List (Bat V)), AllValid done shown c evs bs → valAll done glob shown c bs evs = (bs, evs)
  | [], _ => rfl
  | b :: older, ⟨h, h'⟩ => by
    simp only [valAll, valAll_id done glob shown c evs older h', valB]
    rw [valB_id done glob shown c older b evs _ (fun j hj => h j (List.mem_range.1 hj))]

/-- **A changed dependency starts a new evaluation at once** (async.derived.rerun): if the committed
  evaluation of async signal `j` has read a source or a derived, before or after an await, whose value
  the update `ws` changes, the update starts an evaluation of `j`, which reads the changed state. The
  only exception is an evaluation of `j` that an earlier open batch, included in the view of the
  update, has started: if it has read none of the values that the update replaces, it goes on, and
  reads the changed state when it gets there. A change of an async derived that `j` has read is the
  subject of `async_dependency`. -/
theorem update_starts {c : Cmp V} {S : St V} (h : Reach c S) {j e : Nat} (he : S.shown j = some e) {x : E V}
    (hx : S.evs[e]? = some (j, x)) {k : Sig} {v0 : V} (hd : (.sig k, v0) ∈ x.deps) (ws : List (Nat × V))
    (hne : vals c (ownSrc S.done { ids := [S.clock], ws := stamp S.clock ws }) k ≠ v0) :
    (∃ e' W, S.evs.length ≤ e' ∧ (step c S (.update ws)).evs[e']? = some (j, start W (c.prog j)) ∧
      ∀ s, W.view (.sig s) = vals c (viewSrc S.done S.bs { ids := [S.clock], ws := stamp S.clock ws }) s) ∨
    ∃ a ∈ included S.bs { ids := [S.clock], ws := stamp S.clock ws }, ∃ e' x', a.cur j = some e' ∧ S.evs[e']? = some (j, x') ∧
      ∀ s v, (.sig s, v) ∈ x'.deps → vals c (viewSrc S.done S.bs { ids := [S.clock], ws := stamp S.clock ws }) s = v := by
  have hi := reach_inv h
  have hp := apply_pre hi (.update ws)
  have hjn := (hi.evs e j x hx).2
  simp only [step, flush]
  generalize hnb : ({ ids := [S.clock], ws := stamp S.clock ws } : Bat V) = nb at hne ⊢
  have hb : (apply c S (.update ws)).bs = nb :: S.bs := by rw [← hnb]; rfl
  have hnc : nb.cur = fun _ => none := by rw [← hnb]
  have hnl : nb.last = fun _ => none := by rw [← hnb]
  by_cases hst : Stale S.done S.shown c S.bs nb S.evs j
  · refine .inl ?_
    obtain ⟨_, _, _, _, _, b6⟩ := foldl_spec S.done (apply c S (.update ws)).glob (shown := S.shown) c S.bs (List.range c.n)
      (nb, S.evs) List.pairwise_lt_range (by simp) (batOk_new _ _ hnc hnl) hi.shown hi.evs hi.curs
    obtain ⟨e', b, evs, q1, q2, q4⟩ := b6 j (List.mem_range.2 hjn) hst
    refine ⟨e', worldOf S.done (apply c S (.update ws)).glob evs S.shown c S.bs b j e', q1, ?_, fun s => ?_⟩
    · refine pre_get (settle_inv _ (validate_inv hp).1).2 ?_
      have : (validate c (apply c S (.update ws))).evs = (valB S.done (apply c S (.update ws)).glob S.shown c S.bs nb S.evs).2 := by
        simp only [validate, hb, valAll]
        show (valB S.done _ S.shown c (valAll S.done _ S.shown c S.bs S.evs).1 nb (valAll S.done _ S.shown c S.bs S.evs).2).2 = _
        rw [valAll_id _ _ _ _ _ _ hi.valid]
      rw [this]
      exact q4
    · show vals c (viewSrc S.done S.bs b) s = _
      rw [(srcs_eq S.done q2 S.bs).1]
  · refine .inr ?_
    cases hu : used S.bs nb j with
    | none => exact absurd ⟨e, x, k, v0, hx, hd, .inr ⟨hu, he, hne⟩⟩ hst
    | some e' =>
      obtain ⟨x', hx'⟩ := used_ok (batOk_new S.evs nb hnc hnl).cur hi.curs hu
      rcases used_cases hu with h1 | ⟨_, a, ha, _, hae⟩
      · rw [hnc] at h1; simp at h1
      · exact ⟨a, ha, e', x', hae, hx', fun s v hsv =>
          Classical.byContradiction fun hn => hst ⟨e', x', s, v, hx', hsv, .inl ⟨hu, hn⟩⟩⟩

/-! ## The write of an update -/

/-- What is known of the write of `v` to `s` by update `t` (sec-async-commit): it is in the open batch of
  the update, which writes `s` with it or a later write; or it has been committed, possibly replaced
  by a later write. -/
structure Track (t s : Nat) (v : V) (done : Nat → V × Nat) (bs : List (Bat V)) : Prop where
  held : (∃ b ∈ bs, b.fork = false ∧ t ∈ b.ids ∧ ∃ w, b.ws.lookup s = some w ∧ t ≤ w.2) ∨ t ≤ (done s).2
  uniqB : ∀ b ∈ bs, ∀ w, b.ws.lookup s = some w → w.2 = t → w.1 = v
  uniqD : (done s).2 = t → (done s).1 = v

omit [DecidableEq V] [Inhabited V] in
theorem Track.same {t s : Nat} {v : V} {done : Nat → V × Nat} {bs bs' : List (Bat V)} (h : Track t s v done bs)
    (hs : Sames bs bs') : Track t s v done bs' where
  held := h.held.imp (fun ⟨b, hb, h1, h2, w, h3, h4⟩ =>
    let ⟨b', hb', q⟩ := hs.mem' b hb
    ⟨b', hb', q.fork.trans h1, q.ids ▸ h2, w, q.ws ▸ h3, h4⟩) id
  uniqB b' hb' w hw := let ⟨b, hb, q⟩ := hs.mem b' hb'; h.uniqB b hb w (q.ws ▸ hw)
  uniqD := h.uniqD

theorem Track.commit {c : Cmp V} {S : St V} (hi : Inv c S) {t s : Nat} {v : V} (h : Track t s v S.done S.bs) {r}
    (hr : next c.n S.evs S.bs = some r) : Track t s v (commit S r.1 r.2).done (commit S r.1 r.2).bs := by
  obtain ⟨l, b, older, hbs, hrd, hcase⟩ := next_some hr
  have hbf := (ready_iff.1 hrd).1
  have hbm : b ∈ S.bs := by rw [hbs]; simp
  have hord := hi.ord
  rw [hbs] at hord
  have hob := (hord.at).1 hbf
  rcases hcase with ⟨rfl, hm⟩ | ⟨older', rfl, hm⟩
  · have hsub : ∀ x ∈ l ++ older, x ∈ S.bs := by
      intro x hx; rw [hbs]; rcases List.mem_append.1 hx with hx | hx <;> simp [hx]
    refine ⟨?_, fun x hx => h.uniqB x (hsub x hx), ?_⟩
    · rcases h.held with ⟨a, ha, h1, h2, w, h3, h4⟩ | hh
      · rw [hbs] at ha
        simp only [List.mem_append, List.mem_cons] at ha
        by_cases hab : a = b
        · subst hab
          exact .inr (show t ≤ ((a.ws.lookup s).getD (S.done s)).2 by rw [h3]; exact h4)
        · refine .inl ⟨a, ?_, h1, h2, w, h3, h4⟩
          show a ∈ l ++ older
          rcases ha with ha | ha | ha
          · simp [ha]
          · exact absurd ha hab
          · simp [ha]
      · refine .inr (show t ≤ ((b.ws.lookup s).getD (S.done s)).2 from ?_)
        cases hb : b.ws.lookup s with
        | none => exact hh
        | some w => exact Nat.le_trans hh (Nat.le_of_lt (hob s w hb).1)
    · show ((b.ws.lookup s).getD (S.done s)).2 = t → ((b.ws.lookup s).getD (S.done s)).1 = v
      cases hb : b.ws.lookup s with
      | none => exact h.uniqD
      | some w => exact h.uniqB b hbm w hb
  · obtain ⟨m1, a, m2, rfl, rfl, haf, _, hm1⟩ := mergeInto_some hm
    have ham : a ∈ S.bs := by rw [hbs]; simp
    have hin : merge b a ∈ l ++ (m1 ++ merge b a :: m2) := by simp
    refine ⟨?_, ?_, h.uniqD⟩
    · refine h.held.imp ?_ id
      rintro ⟨x, hx, h1, h2, w, h3, h4⟩
      rw [hbs] at hx
      simp only [List.mem_append, List.mem_cons] at hx
      by_cases hxb : x = b
      · subst hxb
        exact ⟨_, hin, haf, by simp [merge, h2], w, by rw [lookup_merge, h3, Option.some_or], h4⟩
      · by_cases hxa : x = a
        · subst hxa
          refine ⟨_, hin, haf, by simp [merge, h2], ?_⟩
          rw [lookup_merge]
          cases hb : b.ws.lookup s with
          | none => exact ⟨w, by simp [h3], h4⟩
          | some w' => exact ⟨w', rfl, Nat.le_trans h4 (Nat.le_of_lt ((hob s w' hb).2 x (by simp) haf w h3))⟩
        · refine ⟨x, ?_, h1, h2, w, h3, h4⟩
          show x ∈ l ++ (m1 ++ merge b a :: m2)
          rcases hx with hx | hx | hx | hx | hx
          · simp [hx]
          · exact absurd hx hxb
          · simp [hx]
          · exact absurd hx hxa
          · simp [hx]
    · intro x hx w hw
      have hx : x ∈ l ++ (m1 ++ merge b a :: m2) := hx
      simp only [List.mem_append, List.mem_cons] at hx
      have hS : ∀ y, (y ∈ l ∨ y ∈ m1 ∨ y ∈ m2) → y ∈ S.bs := by
        intro y hy; rw [hbs]; rcases hy with hy | hy | hy <;> simp [hy]
      rcases hx with hx | hx | rfl | hx
      · exact h.uniqB x (hS x (.inl hx)) w hw
      · exact h.uniqB x (hS x (.inr (.inl hx))) w hw
      · rw [lookup_merge, Option.or_eq_some_iff] at hw
        rcases hw with hw | ⟨_, hw⟩
        · exact h.uniqB b hbm w hw
        · exact h.uniqB a ham w hw
      · exact h.uniqB x (hS x (.inr (.inr hx))) w hw

theorem Track.settle {c : Cmp V} {t s : Nat} {v : V} : ∀ (k : Nat) {S : St V}, Inv c S → Track t s v S.done S.bs →
    Track t s v (settle c k S).done (settle c k S).bs
  | 0, _, _, h => h
  | k + 1, S, hi, h => by
    simp only [Pkg08Async04.settle]
    split
    · exact h
    · next r hr =>
      obtain ⟨h1, _, h2⟩ := validate_inv (commit_pre hi hr)
      exact Track.settle k h1 ((h.commit hi hr).same h2)

theorem Track.flush {c : Cmp V} {S : St V} (hp : Pre c S) {t s : Nat} {v : V} (h : Track t s v S.done S.bs) :
    Track t s v (flush c S).done (flush c S).bs := by
  obtain ⟨h1, _, h2⟩ := validate_inv hp
  exact Track.settle _ h1 (h.same h2)

theorem Track.step {c : Cmp V} {S : St V} (h : Reach c S) {t s : Nat} {v : V} (ht : t < S.clock)
    (hk : Track t s v S.done S.bs) (op : Op V) : Track t s v (step c S op).done (step c S op).bs := by
  refine Track.flush (apply_pre (reach_inv h) op) ?_
  have hnew : ∀ b : Bat V, (∀ w, b.ws.lookup s = some w → w.2 = S.clock) → Track t s v S.done (b :: S.bs) := by
    intro b hw
    refine ⟨hk.held.imp (fun ⟨x, hx, h⟩ => ⟨x, List.mem_cons_of_mem _ hx, h⟩) id, fun x hx w hxw hwt => ?_, hk.uniqD⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · have := hw w hxw; omega
    · exact hk.uniqB x hx w hxw hwt
  cases op with
  | update ws => exact hnew _ (fun w hs => stamp_lookup hs)
  | fork ws => exact hnew _ (fun w hs => stamp_lookup hs)
  | discard i =>
    refine ⟨hk.held.imp (fun ⟨x, hx, h1, h2⟩ => ⟨x, List.mem_filter.2 ⟨hx, by simp [h1]⟩, h1, h2⟩) id,
      fun x hx => hk.uniqB x (List.mem_filter.1 hx).1, hk.uniqD⟩
  | resume e th inp =>
    simp only [apply]
    split
    · exact hk.same (sames_map _ (fun b => same_record b _ _ _) _)
    · exact hk

theorem step_clock (c : Cmp V) (S : St V) (op : Op V) : S.clock ≤ (step c S op).clock := by
  have hs : ∀ (k : Nat) (S : St V), (settle c k S).clock = S.clock := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro S
      simp only [settle]
      split
      · rfl
      · next r _ => rw [ih]; cases hr : r.2 <;> simp [validate, commit]
  have : (step c S op).clock = (apply c S op).clock := by simp only [step, flush, hs]; rfl
  rw [this]
  cases op with
  | resume e th inp => simp only [apply]; split <;> exact Nat.le_refl _
  | discard => exact Nat.le_refl _
  | _ => exact Nat.le_succ _

theorem Track.later {c : Cmp V} {S S' : St V} (h : Reach c S) (hl : Later c S S') {t s : Nat} {v : V} (ht : t < S.clock)
    (hk : Track t s v S.done S.bs) : Track t s v S'.done S'.bs ∧ t < S'.clock := by
  induction hl with
  | refl => exact ⟨hk, ht⟩
  | step op hl ih => exact ⟨ih.1.step (later_reach h hl) ih.2 op, Nat.lt_of_lt_of_le ih.2 (step_clock c _ op)⟩

/-- **The write of an update** (async.derived.rerun, sec-commitbatch step 6): after the update and any
  further inputs, if no open batch contains the update any more, the committed value of every source
  that it wrote is the value that it wrote, or that of a later update. -/
theorem update_committed {c : Cmp V} {S S2 : St V} (h : Reach c S) (ws : List (Nat × V)) {s : Nat} {w : V × Nat}
    (hw : (stamp S.clock ws).lookup s = some w) (hl : Later c (step c S (.update ws)) S2)
    (hc : ∀ b ∈ S2.bs, S.clock ∉ b.ids) :
    S.clock ≤ (S2.done s).2 ∧ ((S2.done s).2 = S.clock → (S2.done s).1 = w.1) := by
  have hi := reach_inv h
  have ht := stamp_lookup hw
  have h0 : Track S.clock s w.1 (apply c S (.update ws)).done (apply c S (.update ws)).bs := by
    refine ⟨.inl ⟨_, List.mem_cons_self, rfl, by simp, w, hw, by omega⟩, fun b hb w' hw' hwt => ?_, fun hd => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp only [hw, Option.some.injEq] at hw'
        rw [hw']
      · have := hi.clockB b hb s w' hw'; omega
    · have h1 := hi.clockD s
      have h2 : (S.done s).2 = S.clock := hd
      omega
  have hclock : S.clock < (step c S (.update ws)).clock := by
    have hs : ∀ (k : Nat) (S : St V), (settle c k S).clock = S.clock := by
      intro k
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro S
        simp only [settle]
        split
        · rfl
        · next r _ => rw [ih]; cases hr : r.2 <;> simp [validate, commit]
    have : (step c S (.update ws)).clock = S.clock + 1 := by simp only [step, flush, hs]; rfl
    omega
  have := (Track.later (.step _ h) hl hclock (Track.flush (apply_pre hi _) h0)).1
  refine ⟨?_, this.uniqD⟩
  rcases this.held with ⟨b, hb, _, h1, _⟩ | h1
  · exact absurd h1 (hc b hb)
  · exact h1

/-! ## async.derived.rerun -/

/-- A finished evaluation keeps its outcome and its dependencies (sec-settlerun, step 2). -/
theorem finished_stable {c : Cmp V} {S : St V} (h : Reach c S) {e j : Nat} {x : E V} (hx : S.evs[e]? = some (j, x))
    (ho : x.out.isSome = true) {S' : St V} (hl : Later c S S') : ∃ x', S'.evs[e]? = some (j, x') ∧ x'.out = x.out ∧ x'.deps = x.deps := by
  induction hl with
  | refl => exact ⟨x, hx, rfl, rfl⟩
  | @step S' op hl ih =>
    obtain ⟨y, hy, h1, h2⟩ := ih
    have key : ∃ x', (apply c S' op).evs[e]? = some (j, x') ∧ x'.out = x.out ∧ x'.deps = x.deps := by
      cases op with
      | resume e' th inp =>
        simp only [apply]
        split
        · next j' x' hx' =>
          by_cases he : e = e'
          · subst he
            rw [hy, Option.some.injEq, Prod.mk.injEq] at hx'
            obtain ⟨rfl, rfl⟩ := hx'
            obtain ⟨h3, h4⟩ := resume_done (worldAt S' c j e S'.bs) th inp (e := y) (by rw [h1]; exact ho)
            exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hy).1, h3.trans h1, h4.trans h2⟩
          · exact ⟨y, by rw [List.getElem?_set_ne (Ne.symm he)]; exact hy, h1, h2⟩
        · exact ⟨y, hy, h1, h2⟩
      | _ => exact ⟨y, hy, h1, h2⟩
    obtain ⟨x', h3, h4⟩ := key
    exact ⟨x', pre_get (flush_inv (apply_pre (reach_inv (later_reach h hl)) op)).2 h3, h4⟩

/-- **A change of a dependency of an async derived** (async.derived.rerun, async.expr.context-restored):
  let the committed evaluation `x` of the async derived `j` have read the source or derived `k` as a
  dependency (before or after any of its awaits, `deps_exact`), and let an update change the value of
  `k`. Then

  - the update starts a new evaluation of `j` at once, in a view with the change (unless an evaluation
    that an included earlier batch has started has read none of the replaced values, and so goes on);
  - after any further inputs, once the batch of the update is no longer open, the committed value of
    each source that the update wrote is that of the update or of a later one; the value of `j` is the
    outcome of an evaluation whose dependencies all have the committed values; and if any dependency
    of `x`, a source, a derived or an async derived, has another value then, it is not the evaluation
    `x`. Readers see this value (`readers_current`). -/
theorem derived_rerun {c : Cmp V} {S : St V} (h : Reach c S) {j e : Nat} (he : S.shown j = some e) {x : E V}
    (hx : S.evs[e]? = some (j, x)) {k : Sig} {v0 : V} (hd : (.sig k, v0) ∈ x.deps) (ws : List (Nat × V))
    (hne : vals c (ownSrc S.done { ids := [S.clock], ws := stamp S.clock ws }) k ≠ v0) :
    ((∃ e' W, S.evs.length ≤ e' ∧ (step c S (.update ws)).evs[e']? = some (j, start W (c.prog j)) ∧
        ∀ s, W.view (.sig s) = vals c (viewSrc S.done S.bs { ids := [S.clock], ws := stamp S.clock ws }) s) ∨
      ∃ a ∈ included S.bs { ids := [S.clock], ws := stamp S.clock ws }, ∃ e' x', a.cur j = some e' ∧ S.evs[e']? = some (j, x') ∧
        ∀ s v, (.sig s, v) ∈ x'.deps → vals c (viewSrc S.done S.bs { ids := [S.clock], ws := stamp S.clock ws }) s = v) ∧
    ∀ S2, Later c (step c S (.update ws)) S2 → (∀ b ∈ S2.bs, S.clock ∉ b.ids) →
      (∀ s w, (stamp S.clock ws).lookup s = some w →
        S.clock ≤ (S2.done s).2 ∧ ((S2.done s).2 = S.clock → (S2.done s).1 = w.1)) ∧
      ∀ e2, S2.shown j = some e2 → ∃ x2, S2.evs[e2]? = some (j, x2) ∧ x2.out.isSome = true ∧
        (∀ d ∈ x2.deps, realK S2.done S2.evs S2.shown c j d.1 = d.2) ∧
        ((∃ d ∈ x.deps, realK S2.done S2.evs S2.shown c j d.1 ≠ d.2) → e2 ≠ e) := by
  refine ⟨update_starts h he hx hd ws hne, fun S2 hl hc => ⟨fun s w hw => update_committed h ws hw hl hc, fun e2 he2 => ?_⟩⟩
  obtain ⟨x2, h1, _, h3, h4⟩ := shown_current (later_reach (.step _ h) hl) he2
  refine ⟨x2, h1, h3, h4, ?_⟩
  rintro ⟨d, hdx, hk⟩ rfl
  obtain ⟨y, hy, _, hyo, _⟩ := shown_current h he
  rw [hx, Option.some.injEq, Prod.mk.injEq] at hy
  have hl' : Later c S S2 := by
    clear hk hdx h1 h3 h4 he2 hc
    induction hl with
    | refl => exact .step _ .refl
    | step op _ ih => exact .step op ih
  obtain ⟨x', h5, _, h6⟩ := finished_stable h hx (by rw [hy.2]; exact hyo) hl'
  rw [h1, Option.some.injEq, Prod.mk.injEq] at h5
  exact hk (h4 _ (by rw [h5.2, h6]; exact hdx))

/-- **State read after an await of the expression is a dependency** (async.expr.context-restored), for
  sources: if the committed evaluation of `j` has read source `s` in the code of the expression itself
  (thread `0`), after anything that came before, and an update writes another value to `s`, then
  the update starts a new evaluation of `j`, or an evaluation that an included earlier batch has
  started has not read `s` with another value than the new one, and goes on. -/
theorem context_restored_rerun {c : Cmp V} {S : St V} (h : Reach c S) {j e : Nat} (he : S.shown j = some e) {x : E V}
    (hx : S.evs[e]? = some (j, x)) {s : Nat} {v0 : V} {t2 t1 : Trace V} (ht : x.tr = t2 ++ (0, .rd (.sig (.src s)) .plain v0) :: t1)
    (ws : List (Nat × V)) {w : V × Nat} (hw : (stamp S.clock ws).lookup s = some w) (hne : w.1 ≠ v0) :
    (∃ e' W, S.evs.length ≤ e' ∧ (step c S (.update ws)).evs[e']? = some (j, start W (c.prog j)) ∧ W.view (.sig (.src s)) = w.1) ∨
    ∃ a ∈ S.bs, ∃ e' x', a.fork = false ∧ a.cur j = some e' ∧ S.evs[e']? = some (j, x') ∧ ∀ v, (.sig (.src s), v) ∈ x'.deps → v = w.1 := by
  have hd := context_restored ((reach_inv h).evs e j x hx).1 ht
  rcases update_starts h he hx hd ws (by simpa [vals, trueVal, ownSrc, hw] using hne) with
    ⟨e', W, h1, h2, h3⟩ | ⟨a, ha, e', x', h1, h2, h3⟩
  · exact .inl ⟨e', W, h1, h2, by rw [h3]; simp [vals, trueVal, viewSrc, hw]⟩
  · obtain ⟨hao, haf⟩ := List.mem_filter.1 ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at haf
    exact .inr ⟨a, hao, e', x', haf.1, h1, h2, fun v hv => by
      simpa [vals, trueVal, viewSrc, hw] using (h3 _ _ hv).symm⟩

/-! ## State that is not a dependency -/

/-- **State that async functions read after their awaits is not a dependency**
  (async.expr.function-not-restored): let no batch be open, and let an update change only values that
  the committed evaluations have not read as dependencies: every plain read of a signal whose value
  changes was made in an async function after an await of that function (or in what this function
  called then). Then the update starts no evaluation and is committed at once, and every async signal
  keeps its value, although a new evaluation could give another one. -/
theorem function_not_restored_update {c : Cmp V} {S : St V} (h : Reach c S) (hbs : S.bs = []) (ws : List (Nat × V))
    (hr : ∀ j e x, S.shown j = some e → S.evs[e]? = some (j, x) → ∀ t2 i k v t1, x.tr = t2 ++ (i, .rd (.sig k) .plain v) :: t1 →
      vals c (ownSrc S.done { ids := [S.clock], ws := stamp S.clock ws }) k ≠ v → InFunctionAfter Lab.isAw t1 i) :
    (step c S (.update ws)).evs = S.evs ∧ (step c S (.update ws)).shown = S.shown ∧ (step c S (.update ws)).bs = [] ∧
      (step c S (.update ws)).done = fun s => ((stamp S.clock ws).lookup s).getD (S.done s) := by
  have hi := reach_inv h
  have hv : ∀ glob, valB S.done glob S.shown c [] { ids := [S.clock], ws := stamp S.clock ws } S.evs =
      ({ ids := [S.clock], ws := stamp S.clock ws }, S.evs) := by
    intro glob
    refine valB_id _ _ _ _ _ _ _ _ (fun j _ => ?_)
    simp only [needs, used, included, List.filter_nil, List.findSome?_nil, Option.or_none]
    cases hs : S.shown j with
    | none => rfl
    | some e =>
      simp only [Bool.not_eq_false']
      obtain ⟨x, hx, hrun, _, hreal⟩ := shown_current h hs
      refine depsOk_iff.2 ⟨_, hx, fun d hd => ?_⟩
      obtain ⟨d1, d2⟩ := d
      cases d1 with
      | asy k => exact hreal _ hd
      | sig k =>
        obtain ⟨t2, i, t1, ht, htr⟩ := (deps_exact hrun _ _).1 hd
        exact Classical.not_not.1 (fun hn => htr (hr j e x hs hx t2 i k d2 t1 ht hn))
  have hready : ready c.n S.evs ({ ids := [S.clock], ws := stamp S.clock ws } : Bat V) = true :=
    ready_iff.2 ⟨rfl, fun j _ e he => by simp at he⟩
  simp only [step, flush, validate, apply, hbs, valAll, hv, List.length_cons, List.length_nil, settle, next, hready,
    ↓reduceIte, mergeInto, commit]
  refine ⟨trivial, ?_, trivial, trivial⟩
  funext j
  simp

end SvelteAsync.Full.Pkg08Async04
