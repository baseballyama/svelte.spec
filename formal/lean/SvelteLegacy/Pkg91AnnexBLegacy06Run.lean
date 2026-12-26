/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-06): when reactive statements run.

  The invariant `Inv` relates the trace of events with the state: every change of a source that a
  statement reads is followed by a run of the statement or has left its effect dirty, and every
  dirty effect has a cause. It holds in every state that an application reaches (`reach_good`), so
  that in a state in which the flush has finished the changes and the runs correspond
  (legacy.reactive.dependencies, legacy.reactive.once-per-flush, legacy.reactive.store,
  legacy.reactive.props, legacy.reactive.dollar-props). The last part is about server rendering
  (legacy.reactive.server).

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy06Static
import SvelteLegacy.Pkg91AnnexBLegacy06Exec

namespace SvelteLegacy.Pkg91AnnexBLegacy06

/-! ## Lists -/

theorem snoc_split {α : Type} {T A B : List α} {e x : α} (h : T ++ [e] = A ++ x :: B) :
    (B = [] ∧ x = e ∧ A = T) ∨ ∃ B', B = B' ++ [e] ∧ T = A ++ x :: B' := by
  rcases List.eq_nil_or_concat B with rfl | ⟨B', b, rfl⟩
  · obtain ⟨h1, h2⟩ := snoc_inj h
    exact Or.inl ⟨rfl, h2.symm, h1.symm⟩
  · have h' : T ++ [e] = (A ++ x :: B') ++ [b] := by rw [h]; simp
    obtain ⟨h1, h2⟩ := snoc_inj h'
    exact Or.inr ⟨B', by rw [h2, List.concat_eq_append], h1⟩

theorem mid_split {α : Type} {t c : α} (hne : t ≠ c) : ∀ {T U A B : List α}, T ++ t :: U = A ++ c :: B →
    (∃ X, B = X ++ t :: U) ∨ ∃ A2, A = T ++ t :: A2 ∧ U = A2 ++ c :: B
  | [], U, A, B, h => by
    cases A with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; exact absurd h.1 hne
    | cons a A =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨A, by rw [h.1]; rfl, h.2⟩
  | u :: T, U, A, B, h => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inl ⟨T, h.2.symm⟩
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases mid_split hne h with h | ⟨A2, rfl, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨A2, rfl, h2⟩

/-! ## The invariant -/

/-- The value of the source `s` after the events `T`: that of its last change. -/
def valAt (app : App) (T : List Ev) (s : Src) : Val :=
  T.foldl (fun acc e => match e with
    | .chg _ s' v => if s' = s then v else acc
    | _ => acc) (app.init s)

/-- A change made by `w` after the events `A` comes too late to make the statement `r` of instance
    `i` run again: `w` is a reactive statement of the same component, and `r` has already run in the
    current run of the reactive statement effects (sec-legacy-reactive-client: "Writes made by a
    reactive statement do not reschedule the reactive statement effects ... of the same
    component"). -/
def Late (i : Nat) (r : RStmt) (w : Who) (A : List Ev) : Prop :=
  (∃ r', w = .stmt i r') ∧ ∃ A1 A2, A = A1 ++ .turn i :: A2 ∧ .turn i ∉ A2 ∧ .run i r ∈ A2

/-- A change of a source that the statement `r` of instance `i` reads, after which `r` has not run
    yet. -/
def Cause (app : App) (i : Nat) (r : RStmt) (T : List Ev) : Prop :=
  ∃ A w s v B, T = A ++ .chg w s v :: B ∧ s ∈ app.reads i r ∧ .run i r ∉ B

theorem Cause.append {app : App} {i : Nat} {r : RStmt} {T : List Ev} (h : Cause app i r T) {e : Ev}
    (he : e ≠ .run i r) : Cause app i r (T ++ [e]) := by
  obtain ⟨A, w, s, v, B, rfl, h1, h2⟩ := h
  exact ⟨A, w, s, v, B ++ [e], by simp, h1, by simp [h2, Ne.symm he]⟩

/-- The invariant of the machine.

* `val`: the current values are those of the trace;
* `real`: every recorded change changed the value of its source;
* `must`: after a change of a source that `r` reads, `r` has run, its effect is dirty, or the
  change came too late;
* `why`: a dirty effect has not run yet or has a cause;
* `first`: every run is the first one of its statement or has a cause;
* `fed`: after a change of the parent's source of an unbound prop, the prop has been brought up to
  date or will be. -/
structure Inv (app : App) (st : St) : Prop where
  val : ∀ s, st.env s = valAt app st.trace s
  real : ∀ A w s v B, st.trace = A ++ .chg w s v :: B → same v (valAt app A s) = false
  must : ∀ i r A w s v B, st.trace = A ++ .chg w s v :: B → s ∈ app.reads i r →
    .run i r ∈ B ∨ st.dirty i r = true ∨ Late i r w A
  why : ∀ i r, st.dirty i r = true → .run i r ∉ st.trace ∨ Cause app i r st.trace
  first : ∀ A i r B, st.trace = A ++ .run i r :: B → .run i r ∉ A ∨ Cause app i r A
  fed : ∀ i p x, (p, x) ∈ app.unbound i → ∀ A w v B,
    st.trace = A ++ .chg w (app.loc (i - 1) x) v :: B →
    st.fed i p = true ∨ ∃ B1 o n B2, B = B1 ++ .sync i p o n :: B2

/-- The events `sync`: `o` is the value of the prop and `n` that of the parent at that point, and
    if they are not SafeEquals, the prop changes to `n`. -/
def SyncOK (app : App) (T : List Ev) : Prop :=
  ∀ A i p o n B, T = A ++ .sync i p o n :: B →
    o = valAt app A (.own i p) ∧ (∃ x, (p, x) ∈ app.unbound i ∧ n = valAt app A (app.loc (i - 1) x)) ∧
      (same n o = true ∨ ∃ B', B = .chg (.sync i) (.own i p) n :: B')

/-- An event that is neither a change, a run nor a `sync`. -/
def Ev.other : Ev → Prop
  | .chg _ _ _ | .run _ _ | .sync _ _ _ _ => False
  | _ => True

theorem valAt_snoc (app : App) (T : List Ev) (e : Ev) (s : Src) :
    valAt app (T ++ [e]) s = match e with
      | .chg _ s' v => if s' = s then v else valAt app T s
      | _ => valAt app T s := by
  unfold valAt
  rw [List.foldl_append]
  cases e <;> rfl

section
variable {app : App}

/-- Recording an event other than a change or a run keeps the invariant, also when it marks props as
    up to date, if it is the `sync` of these props. -/
theorem inv_event {st : St} (h : Inv app st) (e : Ev) (hc : ∀ w s v, e ≠ .chg w s v)
    (hr : ∀ i r, e ≠ .run i r) (fed' : Nat → String → Bool)
    (hf : ∀ i p, fed' i p = false → st.fed i p = false ∨ ∃ o n, e = .sync i p o n) :
    Inv app { st with trace := st.trace ++ [e], fed := fed' } where
  val s := by
    simp only [valAt_snoc, h.val s]
  real A w s v B hs := by
    rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', _, hs'⟩
    · exact absurd he.symm (hc _ _ _)
    · exact h.real A w s v B' hs'
  must i r A w s v B hs hrd := by
    rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', rfl, hs'⟩
    · exact absurd he.symm (hc _ _ _)
    · rcases h.must i r A w s v B' hs' hrd with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr h
  why i r hd := by
    rcases h.why i r hd with h | h
    · left; simp [h, Ne.symm (hr i r)]
    · exact Or.inr (h.append (hr i r))
  first A i r B hs := by
    rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', _, hs'⟩
    · exact absurd he.symm (hr _ _)
    · exact h.first A i r B' hs'
  fed i p x hx A w v B hs := by
    rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', rfl, hs'⟩
    · exact absurd he.symm (hc _ _ _)
    · rcases h.fed i p x hx A w v B' hs' with h | ⟨B1, o, n, B2, rfl⟩
      · cases hf' : fed' i p with
        | true => exact Or.inl hf'
        | false =>
          rcases hf i p hf' with h' | ⟨o, n, rfl⟩
          · rw [h] at h'; exact absurd h' (by decide)
          · exact Or.inr ⟨B', o, n, [], rfl⟩
      · exact Or.inr ⟨B1, o, n, B2 ++ [e], by simp⟩

theorem inv_emit {st : St} (h : Inv app st) (e : Ev) (he : e.other) : Inv app (emit e st) := by
  refine inv_event h e ?_ ?_ st.fed (fun _ _ h => Or.inl h)
  · rintro w s v rfl; exact he
  · rintro i r rfl; exact he

/-- The invariant depends on the values, the dirty effects, the props and the trace only. -/
theorem inv_congr {st st' : St} (h : Inv app st) (h1 : st'.env = st.env) (h2 : st'.dirty = st.dirty)
    (h3 : st'.fed = st.fed) (h4 : st'.trace = st.trace) : Inv app st' where
  val := by rw [h1, h4]; exact h.val
  real := by rw [h4]; exact h.real
  must := by rw [h2, h4]; exact h.must
  why := by rw [h2, h4]; exact h.why
  first := by rw [h4]; exact h.first
  fed := by rw [h3, h4]; exact h.fed

/-- InternalSet keeps the invariant. -/
theorem inv_set {st : St} (h : Inv app st) (w : Who) (s : Src) (v : Val) : Inv app (app.setSrc w s v st) := by
  unfold App.setSrc
  split
  · exact h
  · rename_i hne
    have hne : same v (st.env s) = false := by simpa using hne
    exact {
      val := by
        intro t
        simp only [valAt_snoc]
        by_cases e : t = s
        · subst e; simp
        · simp [e, Ne.symm e, h.val t]
      real := by
        intro A w' s' v' B hs
        rcases snoc_split hs with ⟨_, he, rfl⟩ | ⟨B', _, hs'⟩
        · cases he; rw [← h.val]; exact hne
        · exact h.real A w' s' v' B' hs'
      must := by
        intro i r A w' s' v' B hs hrd
        rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', rfl, hs'⟩
        · cases he
          right; left
          simp [hrd]
        · rcases h.must i r A w' s' v' B' hs' hrd with h | h | h
          · exact Or.inl (List.mem_append_left _ h)
          · right; left; simp [h]
          · exact Or.inr (Or.inr h)
      why := by
        intro i r hd
        simp only [Bool.or_eq_true, List.contains_iff_mem] at hd
        rcases hd with hd | hd
        · rcases h.why i r hd with h | h
          · left; simp [h]
          · exact Or.inr (h.append (by simp))
        · exact Or.inr ⟨st.trace, w, s, v, [], rfl, hd, by simp⟩
      first := by
        intro A i r B hs
        rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', _, hs'⟩
        · cases he
        · exact h.first A i r B' hs'
      fed := by
        intro i p x hx A w' v' B hs
        rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', rfl, hs'⟩
        · left
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          right
          cases he
          exact ⟨(p, x), hx, rfl, rfl⟩
        · rcases h.fed i p x hx A w' v' B' hs' with h | ⟨B1, o, n, B2, rfl⟩
          · left; simp [h]
          · exact Or.inr ⟨B1, o, n, B2 ++ [_], List.append_assoc B1 (_ :: B2) _⟩ }

/-- The start of a run of a dirty statement keeps the invariant. -/
theorem inv_run {st : St} (h : Inv app st) (i : Nat) (r : RStmt) (hd : st.dirty i r = true)
    (ran' : RStmt → Bool) :
    Inv app { st with
      dirty := fun j s => if j = i ∧ s = r then false else st.dirty j s
      ran := ran'
      trace := st.trace ++ [.run i r] } where
  val s := by simp only [valAt_snoc, h.val s]
  real A w s v B hs := by
    rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', _, hs'⟩
    · cases he
    · exact h.real A w s v B' hs'
  must j r' A w s v B hs hrd := by
    rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', rfl, hs'⟩
    · cases he
    · by_cases e : j = i ∧ r' = r
      · obtain ⟨rfl, rfl⟩ := e; left; simp
      · simp only [e, ite_false]
        rcases h.must j r' A w s v B' hs' hrd with h | h
        · exact Or.inl (List.mem_append_left _ h)
        · exact Or.inr h
  why j r' hd' := by
    by_cases e : j = i ∧ r' = r
    · simp [e] at hd'
    · simp only [e, ite_false] at hd'
      have hne : Ev.run i r ≠ .run j r' := by
        intro h; cases h; exact e ⟨rfl, rfl⟩
      rcases h.why j r' hd' with h | h
      · left; simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h, Ne.symm hne⟩
      · exact Or.inr (h.append hne)
  first A j r' B hs := by
    rcases snoc_split hs with ⟨_, he, rfl⟩ | ⟨B', _, hs'⟩
    · cases he; exact h.why i r hd
    · exact h.first A j r' B' hs'
  fed j p x hx A w v B hs := by
    rcases snoc_split hs with ⟨_, he, _⟩ | ⟨B', rfl, hs'⟩
    · cases he
    · rcases h.fed j p x hx A w v B' hs' with h | ⟨B1, o, n, B2, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨B1, o, n, B2 ++ [_], List.append_assoc B1 (_ :: B2) _⟩

theorem syncOK_append {T : List Ev} (h : SyncOK app T) {e : Ev} (he : ∀ i p o n, e ≠ .sync i p o n) :
    SyncOK app (T ++ [e]) := by
  intro A i p o n B hs
  rcases snoc_split hs with ⟨_, h', _⟩ | ⟨B', rfl, hs'⟩
  · exact absurd h'.symm (he _ _ _ _)
  · obtain ⟨h1, h2, h3⟩ := h A i p o n B' hs'
    refine ⟨h1, h2, ?_⟩
    rcases h3 with h3 | ⟨B'', rfl⟩
    · exact Or.inl h3
    · exact Or.inr ⟨B'' ++ [e], rfl⟩

theorem syncOK_set {st : St} (h : SyncOK app st.trace) (w : Who) (s : Src) (v : Val) :
    SyncOK app (app.setSrc w s v st).trace := by
  unfold App.setSrc
  split
  · exact h
  · exact syncOK_append h (by intros; simp)

/-! ## One run of the reactive statement effects -/

/-- The events that a run of the reactive statement effects of instance `i` records. -/
def TurnEv (i : Nat) : Ev → Prop
  | .chg w _ _ => ∃ r, w = .stmt i r
  | .run j _ => j = i
  | .log j _ _ => j = i
  | _ => False

/-- The state during a run of the reactive statement effects of instance `i` that started after the
    events `T0`: the events since then, `ran` tells the statements that have run, and none of them
    has run twice. -/
def During (i : Nat) (T0 : List Ev) (st : St) : Prop :=
  ∃ U, st.trace = T0 ++ .turn i :: U ∧ (∀ e ∈ U, TurnEv i e) ∧
    (∀ r, st.ran r = true ↔ .run i r ∈ U) ∧ ∀ r, U.count (.run i r) ≤ 1

theorem During.append {i : Nat} {T0 : List Ev} {st st' : St} (h : During i T0 st) {e : Ev}
    (he : TurnEv i e) (hr : ∀ r, e ≠ .run i r) (h1 : st'.trace = st.trace ++ [e]) (h2 : st'.ran = st.ran) :
    During i T0 st' := by
  obtain ⟨U, hU, hev, hran, hc⟩ := h
  refine ⟨U ++ [e], by rw [h1, hU]; simp, ?_, ?_, ?_⟩
  · intro e' he'
    rcases List.mem_append.mp he' with h | h
    · exact hev e' h
    · rw [List.mem_singleton.mp h]; exact he
  · intro r; rw [h2, hran r]; simp [Ne.symm (hr r)]
  · intro r
    rw [List.count_append]
    have : List.count (Ev.run i r) [e] = 0 := by
      rw [List.count_eq_zero]; simp [Ne.symm (hr r)]
    have := hc r
    omega

/-- The state between two events of the application, or during a run of the effects. -/
structure Good (app : App) (st : St) : Prop where
  inv : Inv app st
  sync : SyncOK app st.trace
  err : st.err = none

theorem setSrc_ran (w : Who) (s : Src) (v : Val) (st : St) : (app.setSrc w s v st).ran = st.ran := by
  unfold App.setSrc; split <;> rfl

theorem setSrc_err (w : Who) (s : Src) (v : Val) (st : St) : (app.setSrc w s v st).err = st.err := by
  unfold App.setSrc; split <;> rfl

theorem setSrc_dirty (w : Who) (s : Src) (v : Val) (st : St) (i : Nat) (r : RStmt)
    (h : st.dirty i r = true) : (app.setSrc w s v st).dirty i r = true := by
  unfold App.setSrc; split
  · exact h
  · simp [h]

theorem good_set {st : St} (h : Good app st) (w : Who) (s : Src) (v : Val) : Good app (app.setSrc w s v st) :=
  ⟨inv_set h.inv w s v, syncOK_set h.sync w s v, by rw [setSrc_err]; exact h.err⟩

theorem good_emit {st : St} (h : Good app st) (e : Ev) (he : e.other) : Good app (emit e st) :=
  ⟨inv_emit h.inv e he, syncOK_append h.sync (by rintro i p o n rfl; exact he), h.err⟩

/-- The script and the handlers keep the invariant. -/
theorem good_execTop {st : St} (h : Good app st) (w : Who) (i : Nat) (s : Stmt) :
    Good app (app.execTop w i s st) :=
  execTop_pres (Q := Good app) (fun s v _ h => good_set h w s v)
    (fun k v _ h => good_emit h (.log i k v) trivial) s st h

theorem execTop_ran (w : Who) (i : Nat) (s : Stmt) (st : St) : (app.execTop w i s st).ran = st.ran :=
  execTop_pres (Q := fun st' => st'.ran = st.ran) (fun s v _ h => by rw [setSrc_ran]; exact h)
    (fun _ _ _ h => h) s st rfl

theorem execTop_dirty (w : Who) (i j : Nat) (r : RStmt) (s : Stmt) (st : St) (h : st.dirty j r = true) :
    (app.execTop w i s st).dirty j r = true :=
  execTop_pres (Q := fun st' => st'.dirty j r = true) (fun s v _ h => setSrc_dirty w s v _ j r h)
    (fun _ _ _ h => h) s st h

theorem during_set {i : Nat} {T0 : List Ev} {st : St} (h : During i T0 st) (r : RStmt) (s : Src) (v : Val) :
    During i T0 (app.setSrc (.stmt i r) s v st) := by
  unfold App.setSrc
  split
  · exact h
  · exact h.append (e := .chg (.stmt i r) s v) ⟨r, rfl⟩ (by intros; simp) rfl rfl

/-- A step of the pass keeps the invariant. -/
theorem stepR_good {i : Nat} {T0 : List Ev} {st : St} (h : Good app st) (hd : During i T0 st) (r : RStmt) :
    Good app (app.stepR i st r) ∧ During i T0 (app.stepR i st r) := by
  unfold App.stepR
  split
  · rename_i hdr
    unfold App.runEffect
    split
    · -- the statement has already run: its effect becomes clean
      rename_i hran
      obtain ⟨U, hU, hev, hrn, hc⟩ := hd
      refine ⟨⟨?_, h.sync, h.err⟩, U, hU, hev, hrn, hc⟩
      exact {
        val := h.inv.val
        real := h.inv.real
        first := h.inv.first
        fed := h.inv.fed
        why := by
          intro j r' hd'
          by_cases e : j = i ∧ r' = r
          · simp [e] at hd'
          · simp only [e, ite_false] at hd'; exact h.inv.why j r' hd'
        must := by
          intro j r' A w s v B hs hrd
          by_cases e : j = i ∧ r' = r
          · obtain ⟨rfl, rfl⟩ := e
            by_cases hB : Ev.run j r' ∈ B
            · exact Or.inl hB
            · right; right
              have hs' : T0 ++ Ev.turn j :: U = A ++ Ev.chg w s v :: B := by rw [← hU]; exact hs
              have hrU := (hrn r').mp hran
              rcases mid_split (by simp) hs' with ⟨X, rfl⟩ | ⟨A2, rfl, rfl⟩
              · exact absurd (by simp [hrU]) hB
              · refine ⟨hev (.chg w s v) (by simp), T0, A2, rfl, ?_, ?_⟩
                · intro ht; exact (hev _ (List.mem_append_left _ ht)).elim
                · rcases List.mem_append.mp hrU with h | h
                  · exact h
                  · rcases List.mem_cons.mp h with h | h
                    · cases h
                    · exact absurd h hB
          · simp only [e, ite_false]; exact h.inv.must j r' A w s v B hs hrd }
    · rename_i hran
      have hran : st.ran r = false := by simpa using hran
      have h1 : Good app { st with
          dirty := fun j s => if j = i ∧ s = r then false else st.dirty j s
          ran := fun s => if s = r then true else st.ran s
          trace := st.trace ++ [.run i r] } :=
        ⟨inv_run h.inv i r hdr _, syncOK_append h.sync (by intros; simp), h.err⟩
      have h2 : During i T0 { st with
          dirty := fun j s => if j = i ∧ s = r then false else st.dirty j s
          ran := fun s => if s = r then true else st.ran s
          trace := st.trace ++ [.run i r] } := by
        obtain ⟨U, hU, hev, hrn, hc⟩ := hd
        have hnU : Ev.run i r ∉ U := fun hm => by rw [(hrn r).mpr hm] at hran; cases hran
        refine ⟨U ++ [.run i r], by simp [hU], ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with h | h
          · exact hev e h
          · rw [List.mem_singleton.mp h]; rfl
        · intro r'
          by_cases e : r' = r
          · subst e; simp
          · simp [e, hrn r']
        · intro r'
          rw [List.count_append]
          by_cases e : r' = r
          · subst e; rw [List.count_eq_zero.mpr hnU]; simp
          · have : List.count (Ev.run i r') [Ev.run i r] = 0 := by
              rw [List.count_eq_zero]; simp [e]
            have := hc r'; omega
      exact execTop_pres (Q := fun st => Good app st ∧ During i T0 st)
        (fun s v _ h => ⟨good_set h.1 _ s v, during_set h.2 r s v⟩)
        (fun k v _ h => ⟨good_emit h.1 (.log i k v) trivial,
          h.2.append (e := .log i k v) rfl (by intros; simp) rfl rfl⟩) _ _ ⟨h1, h2⟩
  · exact ⟨h, hd⟩

theorem fold_good {i : Nat} {T0 : List Ev} : ∀ (l : List RStmt) (st : St), Good app st → During i T0 st →
    Good app (l.foldl (app.stepR i) st) ∧ During i T0 (l.foldl (app.stepR i) st)
  | [], _, h, hd => ⟨h, hd⟩
  | r :: l, st, h, hd => by
    obtain ⟨h1, h2⟩ := stepR_good h hd r
    exact fold_good l _ h1 h2

theorem stepR_ran_mono (i : Nat) (r r' : RStmt) (st : St) (h : st.ran r = true) :
    (app.stepR i st r').ran r = true := by
  unfold App.stepR App.runEffect
  split
  · split
    · exact h
    · rw [execTop_ran]; simp [h]
  · exact h

theorem stepR_pending (i : Nat) (r r' : RStmt) (st : St) (h : st.dirty i r = true ∨ st.ran r = true) :
    (app.stepR i st r').dirty i r = true ∨ (app.stepR i st r').ran r = true := by
  rcases h with h | h
  · by_cases e : r = r'
    · subst e
      right
      unfold App.stepR App.runEffect
      simp only [h, ite_true]
      split
      · assumption
      · rw [execTop_ran]; simp
    · left
      unfold App.stepR App.runEffect
      split
      · split
        · simp [e, h]
        · apply execTop_dirty; simp [e, h]
      · exact h
  · exact Or.inr (stepR_ran_mono i r r' st h)

theorem fold_ran (i : Nat) (r : RStmt) : ∀ (l : List RStmt) (st : St), r ∈ l →
    (st.dirty i r = true ∨ st.ran r = true) → (l.foldl (app.stepR i) st).ran r = true
  | [], _, h, _ => absurd h List.not_mem_nil
  | r' :: l, st, hm, h => by
    simp only [List.foldl_cons]
    by_cases e : r = r'
    · subst e
      have h1 : (app.stepR i st r).ran r = true := by
        unfold App.stepR App.runEffect
        split
        · split
          · assumption
          · rw [execTop_ran]; simp
        · rename_i hd
          rcases h with h | h
          · exact absurd h hd
          · exact h
      exact mono l _ h1
    · have hm' : r ∈ l := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h e
        · exact h
      exact fold_ran i r l _ hm' (stepR_pending i r r' st h)
where
  mono : ∀ (l : List RStmt) (st : St), st.ran r = true → (l.foldl (app.stepR i) st).ran r = true
    | [], _, h => h
    | r' :: l, st, h => mono l _ (stepR_ran_mono i r r' st h)

/-- Between the runs of the effects, no statement is marked as having run. -/
def Idle (st : St) : Prop := ∀ r, st.ran r = false

theorem syncProp_good (i : Nat) (q : String × String) (hq : q ∈ app.unbound i) (st : St)
    (h : Good app st) : Good app (app.syncProp i st q) := by
  unfold App.syncProp
  split
  · refine ⟨inv_set (inv_event h.inv _ (by intros; simp) (by intros; simp) _ ?_) _ _ _, ?_,
      by rw [setSrc_err]; exact h.err⟩
    · intro j p hf
      by_cases e : j = i ∧ p = q.1
      · obtain ⟨rfl, rfl⟩ := e; exact Or.inr ⟨_, _, rfl⟩
      · simp only [e, ite_false] at hf; exact Or.inl hf
    · intro A j p o n B hs
      have hs0 : ∀ {T : List Ev} {B : List Ev}, T = st.trace →
          T ++ [Ev.sync i q.1 (st.env (.own i q.1)) (st.env (app.loc (i - 1) q.2))] =
            A ++ .sync j p o n :: B →
          (B = [] ∧ j = i ∧ p = q.1 ∧ o = valAt app A (.own i q.1) ∧ n = valAt app A (app.loc (i - 1) q.2) ∧
            o = st.env (.own i q.1) ∧ n = st.env (app.loc (i - 1) q.2)) ∨
          (o = valAt app A (.own j p) ∧ (∃ x, (p, x) ∈ app.unbound j ∧ n = valAt app A (app.loc (j - 1) x)) ∧
            (same n o = true ∨ ∃ B', B = .chg (.sync j) (.own j p) n :: B')) := by
        intro T B hT hs
        subst hT
        rcases snoc_split hs with ⟨h1, h', rfl⟩ | ⟨B', rfl, hs'⟩
        · cases h'
          exact Or.inl ⟨h1, rfl, rfl, h.inv.val _, h.inv.val _, rfl, rfl⟩
        · obtain ⟨h1, h2, h3⟩ := h.sync A j p o n B' hs'
          refine Or.inr ⟨h1, h2, ?_⟩
          rcases h3 with h3 | ⟨B'', rfl⟩
          · exact Or.inl h3
          · exact Or.inr ⟨_, rfl⟩
      unfold App.setSrc at hs
      split at hs
      · rename_i hsame
        rcases hs0 rfl hs with ⟨_, rfl, rfl, h1, h2, h3, h4⟩ | h'
        · refine ⟨h1, ⟨q.2, hq, h2⟩, Or.inl ?_⟩
          rw [h3, h4]; exact hsame
        · exact h'
      · rcases snoc_split hs with ⟨_, h', _⟩ | ⟨B', rfl, hs'⟩
        · cases h'
        · rcases hs0 rfl hs' with ⟨rfl, rfl, rfl, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
          · refine ⟨h1, ⟨q.2, hq, h2⟩, Or.inr ⟨[], ?_⟩⟩
            rw [h4]; rfl
          · refine ⟨h1, h2, ?_⟩
            rcases h3 with h3 | ⟨B'', rfl⟩
            · exact Or.inl h3
            · exact Or.inr ⟨_, rfl⟩
  · exact h

theorem syncProp_ran (i : Nat) (q : String × String) (st : St) : (app.syncProp i st q).ran = st.ran := by
  unfold App.syncProp; split
  · rw [setSrc_ran]
  · rfl

theorem syncProp_dirty (i : Nat) (q : String × String) (st : St) (j : Nat) (r : RStmt)
    (h : st.dirty j r = true) : (app.syncProp i st q).dirty j r = true := by
  unfold App.syncProp; split
  · exact setSrc_dirty _ _ _ _ j r h
  · exact h

theorem syncs_spec (i : Nat) : ∀ (l : List (String × String)) (st : St), (∀ q ∈ l, q ∈ app.unbound i) →
    Good app st →
    Good app (l.foldl (app.syncProp i) st) ∧ (l.foldl (app.syncProp i) st).ran = st.ran ∧
      ∀ j r, st.dirty j r = true → (l.foldl (app.syncProp i) st).dirty j r = true
  | [], _, _, h => ⟨h, rfl, fun _ _ h => h⟩
  | q :: l, st, hl, h => by
    obtain ⟨h1, h2, h3⟩ := syncs_spec i l (app.syncProp i st q)
      (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) (syncProp_good i q (hl q List.mem_cons_self) st h)
    exact ⟨h1, h2.trans (syncProp_ran i q st), fun j r hd => h3 j r (syncProp_dirty i q st j r hd)⟩

theorem syncAll_spec (i : Nat) (st : St) (h : Good app st) :
    Good app (app.syncAll i st) ∧ (app.syncAll i st).ran = st.ran ∧
      ∀ j r, st.dirty j r = true → (app.syncAll i st).dirty j r = true :=
  syncs_spec i _ st (fun _ h => h) h

/-- **A run of the reactive statement effects** (legacy.reactive.once-per-flush,
    sec-legacy-reactive-client). In one run of the reactive statement effects of instance `i`, every
    event is a run, a write or an output of a statement of `i`; no statement runs twice, however
    many of its dependencies changed; and every statement whose effect is dirty when the run
    starts runs. -/
theorem turn_runs (i : Nat) (st : St) (h : Good app st) (hi : Idle st) :
    Good app (app.turn i st) ∧ Idle (app.turn i st) ∧
    ∃ U, (app.turn i st).trace = (app.syncAll i st).trace ++ .turn i :: U ∧
      (∀ e ∈ U, TurnEv i e) ∧ (∀ r, U.count (.run i r) ≤ 1) ∧
      ∀ r ∈ app.order i, (app.syncAll i st).dirty i r = true → .run i r ∈ U := by
  obtain ⟨hs, hr, _⟩ := syncAll_spec i st h
  have hg := good_emit hs (.turn i) trivial
  have hd : During i (app.syncAll i st).trace (emit (.turn i) (app.syncAll i st)) := by
    refine ⟨[], rfl, by simp, ?_, by simp⟩
    intro r
    show (app.syncAll i st).ran r = true ↔ _
    rw [hr, hi r]; simp
  obtain ⟨g1, d1⟩ := fold_good (app.order i) _ hg hd
  obtain ⟨g2, d2⟩ := fold_good (app.order i) _ g1 d1
  refine ⟨⟨inv_congr g2.inv rfl rfl rfl rfl, g2.sync, g2.err⟩, fun _ => rfl, ?_⟩
  obtain ⟨U, hU, hev, hrn, hc⟩ := d2
  refine ⟨U, hU, hev, hc, ?_⟩
  intro r hro hdr
  refine (hrn r).mp ?_
  exact fold_ran i r _ _ hro (Or.inr (fold_ran i r _ (emit (.turn i) (app.syncAll i st)) hro (Or.inl hdr)))

/-! ## The states that an application reaches -/

theorem batch_good (st : St) (h : Good app st) (hi : Idle st) :
    Good app (app.batch st) ∧ Idle (app.batch st) := by
  unfold App.batch
  generalize app.ids = l
  induction l generalizing st with
  | nil => exact ⟨h, hi⟩
  | cons i l ih =>
    obtain ⟨h1, h2, _⟩ := turn_runs i st h hi
    exact ih _ h1 h2

theorem flush_good : ∀ (n : Nat) (st : St), Good app st → Idle st →
    Good app (app.flush n st) ∧ Idle (app.flush n st)
  | 0, _, h, hi => ⟨h, hi⟩
  | n + 1, st, h, hi => by
    unfold App.flush
    split
    · obtain ⟨h1, h2⟩ := batch_good st h hi
      exact flush_good n _ h1 h2
    · exact ⟨h, hi⟩

theorem start_good : Good app app.start ∧ Idle app.start := by
  refine ⟨⟨?_, ?_, rfl⟩, fun _ => rfl⟩
  · exact {
      val := fun _ => rfl
      real := fun A _ _ _ B h => by simp [App.start] at h
      must := fun _ _ A _ _ _ B h => by simp [App.start] at h
      why := fun _ _ _ => Or.inl (by simp [App.start])
      first := fun A _ _ B h => by simp [App.start] at h
      fed := fun _ _ _ _ _ _ _ _ _ => Or.inl rfl }
  · intro A i p o n B h; simp [App.start] at h

theorem create_good (i : Nat) (st : St) (h : Good app st) (hi : Idle st) :
    Good app (app.create st i) ∧ Idle (app.create st i) := by
  obtain ⟨h1, h2, _⟩ := syncAll_spec i st h
  have h3 : Good app (app.runScript i (app.syncAll i st)) :=
    good_execTop (good_emit h1 (.script i) trivial) _ _ _
  have h4 : Idle (app.runScript i (app.syncAll i st)) := by
    intro r
    unfold App.runScript
    rw [execTop_ran]
    show (app.syncAll i st).ran r = false
    rw [h2]; exact hi r
  obtain ⟨g1, g2, _⟩ := turn_runs i _ h3 h4
  exact ⟨g1, g2⟩

/-- The states that an application reaches: it is mounted, and then event handlers run, each
    followed by a flush (of at most `n` batches). -/
inductive Reach (app : App) : St → Prop where
  | mount (n : Nat) : Reach app (app.mount n)
  | event {st : St} (n i : Nat) (s : Stmt) : Reach app st → Reach app (app.event n st i s)

/-- Every reached state satisfies the invariant, and no reactive statement, script or handler has
    thrown (legacy.reactive.writes). -/
theorem reach_good {st : St} (h : Reach app st) : Good app st ∧ Idle st := by
  induction h with
  | mount n =>
    have : ∀ (l : List Nat) (st : St), Good app st → Idle st →
        Good app (l.foldl app.create st) ∧ Idle (l.foldl app.create st) := by
      intro l
      induction l with
      | nil => intro st h hi; exact ⟨h, hi⟩
      | cons i l ih =>
        intro st h hi
        obtain ⟨h1, h2⟩ := create_good i st h hi
        exact ih _ h1 h2
    obtain ⟨h1, h2⟩ := this app.ids app.start start_good.1 start_good.2
    exact flush_good n _ h1 h2
  | event n i s _ ih =>
    refine flush_good n _ (good_execTop ih.1 _ _ _) ?_
    intro r; rw [execTop_ran]; exact ih.2 r

/-- **No reactive statement throws** (legacy.reactive.writes). In every state that an application
    reaches, whatever its reactive statements assign (state, implicitly declared bindings, props,
    stores), no error has been recorded; in particular CheckMutation has not reported
    `state_unsafe_mutation`. -/
theorem reactive_writes_ok {st : St} (h : Reach app st) : st.err = none := (reach_good h).1.err

/-! ## Runs and changes -/

/-- The flush has finished: nothing is dirty. -/
def Settled (app : App) (st : St) : Prop := app.pending st = false

theorem settled_clean {st : St} (h : Settled app st) {i : Nat} (hi : i < app.insts.length) :
    (∀ r ∈ app.order i, st.dirty i r = false) ∧ ∀ q ∈ app.unbound i, st.fed i q.1 = false := by
  unfold Settled App.pending at h
  simp only [List.any_eq_false, Bool.or_eq_true, not_or, Bool.not_eq_true] at h
  exact h i (List.mem_range.mpr hi)

/-- After a change of a source that `r` reads, `r` runs, unless the change came too late. -/
theorem change_runs {st : St} (h : Reach app st) (hs : Settled app st) {i : Nat}
    (hi : i < app.insts.length) {r : RStmt} (hr : r ∈ app.order i) {A B : List Ev} {w : Who} {s : Src}
    {v : Val} (ht : st.trace = A ++ .chg w s v :: B) (hrd : s ∈ app.reads i r) :
    .run i r ∈ B ∨ Late i r w A := by
  rcases (reach_good h).1.inv.must i r A w s v B ht hrd with h1 | h1 | h1
  · exact Or.inl h1
  · rw [(settled_clean hs hi).1 r hr] at h1; cases h1
  · exact Or.inr h1

/-- **A change made elsewhere** (legacy.reactive.once-per-flush). When a source that the statement
    `r` of instance `i` reads is changed by anything but a reactive statement of the same component
    (an event handler, the script or a reactive statement of a child instance that writes a prop bound
    with `bind:`), `r` runs after that change, before the flush ends, even if it had already run
    in that flush. -/
theorem later_write_reruns {st : St} (h : Reach app st) (hs : Settled app st) {i : Nat}
    (hi : i < app.insts.length) {r : RStmt} (hr : r ∈ app.order i) {A B : List Ev} {w : Who} {s : Src}
    {v : Val} (ht : st.trace = A ++ .chg w s v :: B) (hrd : s ∈ app.reads i r)
    (hw : ∀ r', w ≠ .stmt i r') : .run i r ∈ B := by
  rcases change_runs h hs hi hr ht hrd with h1 | ⟨⟨r', h1⟩, _⟩
  · exact h1
  · exact absurd h1 (hw r')

/-- **One more batch is enough** (legacy.reactive.once-per-flush), whether or not the flush ends:
    a statement of instance `i` whose effect is dirty when a batch starts runs in that batch. -/
theorem batch_runs_dirty {st : St} (h : Reach app st) {i : Nat} (hi : i < app.insts.length)
    {r : RStmt} (hr : r ∈ app.order i) (hd : st.dirty i r = true) :
    ∃ F, (app.batch st).trace = st.trace ++ F ∧ .run i r ∈ F := by
  obtain ⟨hg, hid⟩ := reach_good h
  have hsync : ∀ j (st : St), ∃ F, (app.syncAll j st).trace = st.trace ++ F := by
    intro j st
    unfold App.syncAll
    generalize app.unbound j = l
    induction l generalizing st with
    | nil => exact ⟨[], by simp⟩
    | cons q l ih =>
      obtain ⟨F, hF⟩ := ih (app.syncProp j st q)
      have : ∃ F, (app.syncProp j st q).trace = st.trace ++ F := by
        unfold App.syncProp App.setSrc
        split
        · split
          · exact ⟨_, rfl⟩
          · exact ⟨_, by simp only [List.append_assoc]; rfl⟩
        · exact ⟨[], by simp⟩
      obtain ⟨F', hF'⟩ := this
      exact ⟨F' ++ F, by simp only [List.foldl_cons, hF, hF', List.append_assoc]⟩
  unfold App.batch
  have key : ∀ (l : List Nat) (st : St), Good app st → Idle st →
      ∃ F, (l.foldl (fun st i => app.turn i st) st).trace = st.trace ++ F ∧
        (i ∈ l → st.dirty i r = true → .run i r ∈ F) := by
    intro l
    induction l with
    | nil => intro st _ _; exact ⟨[], by simp, fun h => absurd h List.not_mem_nil⟩
    | cons j l ih =>
      intro st hg hid
      obtain ⟨h1, h2, U, hU, hev, _, hall⟩ := turn_runs j st hg hid
      obtain ⟨F, hF, hrun⟩ := ih _ h1 h2
      obtain ⟨S, hS⟩ := hsync j st
      refine ⟨S ++ .turn j :: U ++ F, by simp only [List.foldl_cons, hF, hU, hS]; simp, ?_⟩
      intro hm hd
      by_cases hj : i = j
      · subst hj
        have := hall r hr ((syncAll_spec i st hg).2.2 i r hd)
        simp [this]
      · have hd' : (app.turn j st).dirty i r = true := by
          have h0 := (syncAll_spec j st hg).2.2 i r hd
          have hstep : ∀ (r' : RStmt) (st : St), st.dirty i r = true → (app.stepR j st r').dirty i r = true := by
            intro r' st hd
            unfold App.stepR App.runEffect
            split
            · split
              · simp [hj, hd]
              · apply execTop_dirty; simp [hj, hd]
            · exact hd
          have hfold : ∀ (l : List RStmt) (st : St), st.dirty i r = true →
              (l.foldl (app.stepR j) st).dirty i r = true := by
            intro l
            induction l with
            | nil => intro st h; exact h
            | cons r' l ih => intro st h; exact ih _ (hstep r' st h)
          exact hfold _ _ (hfold _ _ h0)
        have hm' : i ∈ l := by
          rcases List.mem_cons.mp hm with h | h
          · exact absurd h hj
          · exact h
        have := hrun hm' hd'
        simp [this]
  obtain ⟨F, hF, hrun⟩ := key app.ids st hg hid
  exact ⟨F, hF, hrun (List.mem_range.mpr hi) hd⟩

/-- What a script, a statement or a handler records: its own writes and its console output. -/
theorem execTop_events (w : Who) (i : Nat) (s : Stmt) (st : St) :
    ∃ H, (app.execTop w i s st).trace = st.trace ++ H ∧
      ∀ e ∈ H, (∃ s v, e = .chg w s v) ∨ ∃ k v, e = .log i k v := by
  refine execTop_pres (Q := fun st' => ∃ H, st'.trace = st.trace ++ H ∧
    ∀ e ∈ H, (∃ s v, e = .chg w s v) ∨ ∃ k v, e = .log i k v) ?_ ?_ s st ⟨[], by simp, by simp⟩
  · rintro s v st' ⟨H, hH, hm⟩
    unfold App.setSrc
    split
    · exact ⟨H, hH, hm⟩
    · refine ⟨H ++ [.chg w s v], by simp [hH], ?_⟩
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact hm e h
      · exact Or.inl ⟨s, v, List.mem_singleton.mp h⟩
  · rintro k v st' ⟨H, hH, hm⟩
    refine ⟨H ++ [.log i k v], by simp [emit, hH], ?_⟩
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hm e h
    · exact Or.inr ⟨k, v, List.mem_singleton.mp h⟩

/-- A flush only adds to the trace. -/
theorem flush_append : ∀ (n : Nat) (st : St), ∃ F, (app.flush n st).trace = st.trace ++ F
  | 0, st => ⟨[], by simp [App.flush]⟩
  | n + 1, st => by
    have hset : ∀ (w : Who) (s : Src) (v : Val) (st : St), ∃ F, (app.setSrc w s v st).trace = st.trace ++ F := by
      intro w s v st; unfold App.setSrc; split
      · exact ⟨[], by simp⟩
      · exact ⟨_, rfl⟩
    have hfold : ∀ {α : Type} (f : St → α → St), (∀ st a, ∃ F, (f st a).trace = st.trace ++ F) →
        ∀ (l : List α) (st : St), ∃ F, (l.foldl f st).trace = st.trace ++ F := by
      intro α f hf l
      induction l with
      | nil => intro st; exact ⟨[], by simp⟩
      | cons a l ih =>
        intro st
        obtain ⟨F, hF⟩ := hf st a
        obtain ⟨F', hF'⟩ := ih (f st a)
        exact ⟨F ++ F', by simp only [List.foldl_cons, hF', hF, List.append_assoc]⟩
    have hsync : ∀ (i : Nat) (st : St) (q : String × String), ∃ F, (app.syncProp i st q).trace = st.trace ++ F := by
      intro i st q; unfold App.syncProp; split
      · obtain ⟨F, hF⟩ := hset (.sync i) (.own i q.1) (st.env (app.loc (i - 1) q.2))
          { st with
            fed := fun j p => if j = i ∧ p = q.1 then false else st.fed j p
            trace := st.trace ++ [.sync i q.1 (st.env (.own i q.1)) (st.env (app.loc (i - 1) q.2))] }
        exact ⟨_, by rw [hF, List.append_assoc]⟩
      · exact ⟨[], by simp⟩
    have hstep : ∀ (i : Nat) (st : St) (r : RStmt), ∃ F, (app.stepR i st r).trace = st.trace ++ F := by
      intro i st r; unfold App.stepR App.runEffect; split
      · split
        · exact ⟨[], by simp⟩
        · obtain ⟨H, hH, _⟩ := execTop_events (app := app) (.stmt i r) i (app.body i r)
            { st with
              dirty := fun j s => if j = i ∧ s = r then false else st.dirty j s
              ran := fun s => if s = r then true else st.ran s
              trace := st.trace ++ [.run i r] }
          exact ⟨_, by rw [hH, List.append_assoc]⟩
      · exact ⟨[], by simp⟩
    have hturn : ∀ (st : St) (i : Nat), ∃ F, (app.turn i st).trace = st.trace ++ F := by
      intro st i
      obtain ⟨F1, h1⟩ := hfold _ (hsync i) (app.unbound i) st
      obtain ⟨F2, h2⟩ := hfold _ (hstep i) (app.order i) (emit (.turn i) (app.syncAll i st))
      obtain ⟨F3, h3⟩ := hfold _ (hstep i) (app.order i) (app.pass i (emit (.turn i) (app.syncAll i st)))
      refine ⟨F1 ++ [.turn i] ++ F2 ++ F3, ?_⟩
      show (app.pass i (app.pass i (emit (.turn i) (app.syncAll i st)))).trace = _
      unfold App.pass at h3 ⊢
      rw [h3, h2]
      show ((app.syncAll i st).trace ++ [Ev.turn i]) ++ F2 ++ F3 = _
      unfold App.syncAll
      rw [h1]; simp
    unfold App.flush
    split
    · obtain ⟨F, hF⟩ := hfold _ hturn app.ids st
      obtain ⟨F', hF'⟩ := flush_append n (app.batch st)
      exact ⟨F ++ F', by rw [hF']; unfold App.batch; rw [hF, List.append_assoc]⟩
    · exact ⟨[], by simp⟩

/-- **Changes made before a flush cause one run** (legacy.reactive.once-per-flush). An event handler
    records the events `H`, among which there is no run of a reactive statement; then the flush
    records `F`. If the handler changed one or more of the sources that `r` reads, however many and
    however often, `r` runs in the flush. It runs once, unless the flush itself changes a source
    that `r` reads. -/
theorem event_one_run {st : St} (h : Reach app st) (n j : Nat) (s : Stmt)
    (hs : Settled app (app.event n st j s)) {i : Nat} (hi : i < app.insts.length) {r : RStmt}
    (hr : r ∈ app.order i) :
    ∃ H F, (app.execTop .handler j s st).trace = st.trace ++ H ∧
      (app.event n st j s).trace = st.trace ++ H ++ F ∧ (∀ k r', .run k r' ∉ H) ∧
      ((∃ w t v, .chg w t v ∈ H ∧ t ∈ app.reads i r) → .run i r ∈ F) ∧
      ((∀ w t v, .chg w t v ∈ F → t ∉ app.reads i r) → F.count (.run i r) ≤ 1) := by
  obtain ⟨H, hH, hev⟩ := execTop_events (app := app) .handler j s st
  obtain ⟨F, hF⟩ := flush_append (app := app) n (app.execTop .handler j s st)
  have ht : (app.event n st j s).trace = st.trace ++ H ++ F := by
    unfold App.event; rw [hF, hH]
  have hno : ∀ k r', Ev.run k r' ∉ H := by
    intro k r' hm
    rcases hev _ hm with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have h' : Reach app (app.event n st j s) := .event n j s h
  refine ⟨H, F, hH, ht, hno, ?_, ?_⟩
  · rintro ⟨w, t, v, hm, hrd⟩
    have hw : w = .handler := by
      rcases hev _ hm with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      rfl
    obtain ⟨H1, H2, rfl⟩ := List.append_of_mem hm
    have := later_write_reruns h' hs hi hr (A := st.trace ++ H1) (B := H2 ++ F) (w := w) (v := v)
      (by rw [ht]; simp) hrd
      (by rw [hw]; intros; simp)
    rcases List.mem_append.mp this with h | h
    · exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ h)) (hno i r)
    · exact h
  · intro hq
    -- a second run would follow a change that the flush made
    rcases Nat.lt_or_ge 1 (F.count (.run i r)) with hc | hc
    · exfalso
      obtain ⟨F1, F2, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (Nat.lt_of_succ_lt hc))
      have hc2 : 0 < (F1 ++ F2).count (.run i r) := by
        simp only [List.count_append, List.count_cons_self] at hc ⊢; omega
      have : ∃ G1 G2 G3, F1 ++ .run i r :: F2 = G1 ++ .run i r :: G2 ++ .run i r :: G3 := by
        rcases List.mem_append.mp (List.count_pos_iff.mp hc2) with hm | hm
        · obtain ⟨a, b, rfl⟩ := List.append_of_mem hm; exact ⟨a, b, F2, by simp⟩
        · obtain ⟨a, b, rfl⟩ := List.append_of_mem hm; exact ⟨F1, a, b, by simp⟩
      obtain ⟨G1, G2, G3, hG⟩ := this
      rw [hG] at ht hq
      rcases (reach_good h').1.inv.first (st.trace ++ H ++ G1 ++ .run i r :: G2) i r G3
        (by rw [ht]; simp) with h1 | ⟨A1, w, t, v, A2, he, hrd, hn⟩
      · exact h1 (by simp)
      · rcases mid_split (by simp) he with ⟨X, rfl⟩ | ⟨B, _, rfl⟩
        · exact hn (by simp)
        · exact hq w t v (by simp) hrd
    · exact hc

/-! ## The statements of a component -/

/-- The reactive statements in the order in which they run are those of the source. -/
theorem mem_order {i : Nat} {r : RStmt} (h : r ∈ app.order i) :
    ∃ k b, (app.comp i).bodies[k]? = some b ∧ r = stmtOf k (app.known i) b.reactiveRefs ∧
      app.body i r = b := by
  unfold App.order at h
  split at h
  · rename_i o ho
    have := ((order_perm ho).2 r).mp h
    unfold App.rstmts at this
    obtain ⟨⟨b, k⟩, hp, rfl⟩ := List.mem_map.mp this
    have hk : (app.comp i).bodies[k]? = some b := by
      have := List.mem_zipIdx hp
      obtain ⟨_, hlt, he⟩ := this
      simp only [Nat.sub_zero] at he
      have hlt' : k < (app.comp i).bodies.length := by omega
      rw [List.getElem?_eq_getElem hlt', he]
    refine ⟨k, b, hk, rfl, ?_⟩
    unfold App.body
    show ((app.comp i).bodies[k]?).getD .skip = b
    rw [hk]; rfl
  · simp at h

/-- The sources that a statement reads are those of the names that are its dependencies. -/
theorem mem_reads {i k : Nat} {b : Stmt} {s : Src} :
    s ∈ app.reads i (stmtOf k (app.known i) b.reactiveRefs) ↔
      ∃ n, app.known i n = true ∧ DepS n b ∧ s ∈ app.srcs i n := by
  unfold App.reads
  simp only [List.mem_flatMap, mem_deps_iff, and_assoc]

/-- **A reactive statement runs again when one of its dependencies changes, and only then**
    (legacy.reactive.dependencies). Let the flush have finished, and let `r` be the reactive
    statement with the body `b` of a component. (1) After every change of the source behind a
    binding `n` that `b` references other than as the target of `=` (`DepS`), `r` has run, except
    when the change was made by a reactive statement of the same component after `r` had already
    run in that run of the effects (`Late`). (2) Every run of `r` but the first one comes after a
    change of the source behind such a binding, since the previous run of `r`; and that change
    gave the source a value that is not SafeEquals to the one that it had (3). -/
theorem dependencies_run {st : St} (h : Reach app st) {i : Nat} (hi : i < app.insts.length) {r : RStmt}
    (hr : r ∈ app.order i) :
    (Settled app st → ∀ A w s v B n, st.trace = A ++ .chg w s v :: B →
      app.known i n = true → DepS n (app.body i r) → s ∈ app.srcs i n →
      .run i r ∈ B ∨ Late i r w A) ∧
    (∀ A B, st.trace = A ++ .run i r :: B → .run i r ∈ A →
      ∃ A1 w s v A2 n, A = A1 ++ .chg w s v :: A2 ∧ .run i r ∉ A2 ∧
        app.known i n = true ∧ DepS n (app.body i r) ∧ s ∈ app.srcs i n) ∧
    (∀ A w s v B, st.trace = A ++ .chg w s v :: B → same v (valAt app A s) = false) := by
  obtain ⟨k, b, _, rfl, hb⟩ := mem_order hr
  rw [hb]
  refine ⟨?_, ?_, (reach_good h).1.inv.real⟩
  · intro hs A w s v B n ht hk hd hsrc
    exact change_runs h hs hi hr ht (mem_reads.mpr ⟨n, hk, hd, hsrc⟩)
  · intro A B ht hA
    rcases (reach_good h).1.inv.first A i _ B ht with h1 | ⟨A1, w, s, v, A2, he, hrd, hn⟩
    · exact absurd hA h1
    · obtain ⟨n, hk, hd, hsrc⟩ := mem_reads.mp hrd
      exact ⟨A1, w, s, v, A2, n, he, hn, hk, hd, hsrc⟩

/-- **Bindings that are not reactive** (legacy.reactive.dependencies, legacy.state.module-script). A
    statement whose dependencies are all bindings of the module script runs once only, whatever is
    assigned to them. -/
theorem module_runs_once {st : St} (h : Reach app st) {i : Nat} (hi : i < app.insts.length) {r : RStmt}
    (hr : r ∈ app.order i)
    (hm : ∀ n, app.known i n = true → DepS n (app.body i r) →
      n ≠ "$$props" ∧ n ≠ "$$restProps" ∧ (app.comp i).isModule n = true)
    {A B : List Ev} (ht : st.trace = A ++ .run i r :: B) : .run i r ∉ A := by
  intro hA
  obtain ⟨_, _, s, _, _, n, _, _, hk, hd, hsrc⟩ := (dependencies_run h hi hr).2.1 A B ht hA
  obtain ⟨h1, h2, h3⟩ := hm n hk hd
  unfold App.srcs at hsrc
  simp [h1, h2, h3] at hsrc

/-- **Stores** (legacy.reactive.store). When a reactive statement references `$store`, other than
    as the target of `=`, it runs again after every change of the value of the store, whoever makes
    it (a handler, the script, or a statement of another component; for a statement of the same
    component, unless `r` had already run in that run of the effects). -/
theorem store_runs {st : St} (h : Reach app st) (hs : Settled app st) {i : Nat}
    (hi : i < app.insts.length) {r : RStmt} (hr : r ∈ app.order i) {n : String}
    (hstore : app.stores.any (·.1 == n) = true) (hd : isStore n = true)
    (hp : n ≠ "$$props" ∧ n ≠ "$$restProps") (hdep : DepS n (app.body i r))
    {A B : List Ev} {w : Who} {v : Val} (ht : st.trace = A ++ .chg w (.store n) v :: B) :
    .run i r ∈ B ∨ Late i r w A := by
  refine (dependencies_run h hi hr).1 hs A w _ v B n ht ?_ hdep ?_
  · unfold App.known; simp [hstore]
  · unfold App.srcs
    have : app.loc i n = .store n := by cases i <;> simp [App.loc, hd]
    have hm : (app.comp i).isModule n = false := by unfold Comp.isModule; simp [hd]
    simp [hp.1, hp.2, this, hm]

/-- The names of the props of a component are known. -/
theorem prop_known {i : Nat} {p : String} (h : (app.comp i).isProp p = true) : app.known i p = true := by
  unfold Comp.isProp at h
  unfold App.known Comp.declared
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨d, hd, rfl, _⟩ := h
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨d, hd, rfl⟩))))))

/-- A declared prop is not a binding of the module script. -/
theorem prop_not_module {c : Comp} {p : String} (h : c.isProp p = true) : c.isModule p = false := by
  unfold Comp.isProp at h
  simp only [List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨d, hd, he, _⟩ := h
  have : c.decls.any (·.name == p) = true := List.any_eq_true.mpr ⟨d, hd, he⟩
  unfold Comp.isModule; simp [this]

/-- **Props** (legacy.reactive.props). Let a reactive statement `r` of the child instance `i + 1`
    reference the declared prop `p`, other than as the target of `=`.

    (1) The statement runs again after every change of the prop itself (its source: for a prop
    passed with `bind:`, that of the parent's binding).
    (2) If the parent passes `p={x}`, then after every change of the parent's `x` the prop is
    brought up to date (`sync`: from its value `o` to the value `n` of `x`), and if this changes
    the value of the prop, `r` runs after that. -/
theorem prop_runs {st : St} (h : Reach app st) (hs : Settled app st) {i : Nat}
    (hi : i + 1 < app.insts.length) {r : RStmt} (hr : r ∈ app.order (i + 1)) {p : String}
    (hp : (app.comp (i + 1)).isProp p = true) (hn : isStore p = false)
    (hdep : DepS p (app.body (i + 1) r)) :
    (∀ A w v B, st.trace = A ++ .chg w (app.loc (i + 1) p) v :: B →
      .run (i + 1) r ∈ B ∨ Late (i + 1) r w A) ∧
    ∀ x, (app.inst (i + 1)).passes.lookup p = some (.var x) → (p, Pass.var x) ∈ (app.inst (i + 1)).passes →
      ∀ A w v B, st.trace = A ++ .chg w (app.loc i x) v :: B →
      ∃ B1 o n B2, B = B1 ++ .sync (i + 1) p o n :: B2 ∧
        o = valAt app (A ++ .chg w (app.loc i x) v :: B1) (app.loc (i + 1) p) ∧
        (∃ y, (p, Pass.var y) ∈ (app.inst (i + 1)).passes ∧
          n = valAt app (A ++ .chg w (app.loc i x) v :: B1) (app.loc i y)) ∧
        (same n o = false → .run (i + 1) r ∈ B2) := by
  have hne : p ≠ "$$props" ∧ p ≠ "$$restProps" := by
    constructor <;> (rintro rfl; exact absurd hn (by decide +kernel))
  have hsrc : app.srcs (i + 1) p = [app.loc (i + 1) p] := by unfold App.srcs; simp [hne.1, hne.2, prop_not_module hp]
  have hk := prop_known hp
  refine ⟨fun A w v B ht => (dependencies_run h hi hr).1 hs A w _ v B p ht hk hdep (by simp [hsrc]), ?_⟩
  intro x hl hm A w v B ht
  have hub : ∀ y, (p, y) ∈ app.unbound (i + 1) ↔ (p, Pass.var y) ∈ (app.inst (i + 1)).passes := by
    intro y
    unfold App.unbound
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨⟨q, ps⟩, hq, he⟩
      cases ps with
      | var z =>
        simp only at he
        split at he
        · cases he; exact hq
        · cases he
      | const _ => cases he
      | bind _ => cases he
    · intro hq; exact ⟨_, hq, by simp [hp]⟩
  have hloc : app.loc (i + 1) p = .own (i + 1) p := by
    simp [App.loc, hn, hp, hl]
  obtain ⟨hg, _⟩ := reach_good h
  rcases hg.inv.fed (i + 1) p x ((hub x).mpr hm) A w v B ht with hf | ⟨B1, o, n, B2, rfl⟩
  · rw [(settled_clean hs hi).2 _ ((hub x).mpr hm)] at hf; cases hf
  · obtain ⟨h1, ⟨y, hy, h2⟩, h3⟩ := hg.sync (A ++ .chg w (app.loc i x) v :: B1) (i + 1) p o n B2
      (by rw [ht]; simp)
    refine ⟨B1, o, n, B2, rfl, by rw [hloc]; exact h1, ⟨y, (hub y).mp hy, h2⟩, ?_⟩
    intro hne'
    rcases h3 with h3 | ⟨B', rfl⟩
    · rw [h3] at hne'; cases hne'
    · have := later_write_reruns h hs hi hr
        (A := A ++ .chg w (app.loc i x) v :: B1 ++ [.sync (i + 1) p o n]) (B := B')
        (w := .sync (i + 1)) (s := .own (i + 1) p) (v := n) (by rw [ht]; simp)
        (by
          obtain ⟨k, b, _, rfl, hb⟩ := mem_order hr
          rw [hb] at hdep
          exact mem_reads.mpr ⟨p, hk, hdep, by rw [hsrc, hloc]; simp⟩)
        (by intros; simp)
      exact List.mem_cons_of_mem _ this

/-- **`$$props` and `$$restProps`** (legacy.reactive.dollar-props). Let a reactive statement `r` of
    the child instance `i + 1` reference `$$props`. It runs again after every change of the value
    behind any prop `q` that the parent passes, declared by the component or not. The same holds
    for `$$restProps` and the props that it contains: those that the component does not declare. -/
theorem dollar_props_run {st : St} (h : Reach app st) (hs : Settled app st) {i : Nat}
    (hi : i + 1 < app.insts.length) {r : RStmt} (hr : r ∈ app.order (i + 1))
    {q x : String} {ps : Pass} (hq : (q, ps) ∈ (app.inst (i + 1)).passes) (hps : ps = .var x ∨ ps = .bind x)
    (hdep : DepS "$$props" (app.body (i + 1) r) ∨
      DepS "$$restProps" (app.body (i + 1) r) ∧ (app.comp (i + 1)).isProp q = false)
    {A B : List Ev} {w : Who} {v : Val} (ht : st.trace = A ++ .chg w (app.loc i x) v :: B) :
    .run (i + 1) r ∈ B ∨ Late (i + 1) r w A := by
  have hfeed : app.feedOf (i + 1) ps = some (app.loc i x) := by
    rcases hps with rfl | rfl <;> rfl
  rcases hdep with hd | ⟨hd, hk⟩
  · refine (dependencies_run h hi hr).1 hs A w _ v B "$$props" ht (by simp [App.known]) hd ?_
    unfold App.srcs App.propSrcs
    simp only [ite_true, List.mem_filterMap]
    exact ⟨(q, ps), hq, hfeed⟩
  · refine (dependencies_run h hi hr).1 hs A w _ v B "$$restProps" ht (by simp [App.known]) hd ?_
    unfold App.srcs App.propSrcs
    have hne : ("$$restProps" : String) ≠ "$$props" := by decide
    simp only [hne, ite_false, ite_true, List.mem_filterMap]
    refine ⟨(q, ps), hq, ?_⟩
    simp [hk, hfeed]

/-- **Implicitly declared bindings are reactive** (legacy.reactive.implicit-declaration). Every
    other statement of the component that references an implicitly declared binding runs again when
    the binding changes, whoever assigns it. -/
theorem implicit_runs {st : St} (h : Reach app st) (hs : Settled app st) {i : Nat}
    (hi : i < app.insts.length) {r : RStmt} (hr : r ∈ app.order i) {x : String}
    (hx : x ∈ (app.comp i).implicit) (hdep : DepS x (app.body i r))
    {A B : List Ev} {w : Who} {v : Val} (ht : st.trace = A ++ .chg w (.own i x) v :: B) :
    .run i r ∈ B ∨ Late i r w A := by
  have hns := ((mem_implicit_iff _ x).mp hx).2.2
  have hne : x ≠ "$$props" ∧ x ≠ "$$restProps" := by
    constructor <;> (rintro rfl; exact absurd hns (by decide +kernel))
  obtain ⟨hl, _, hk⟩ := implicit_source app i x hx
  exact (dependencies_run h hi hr).1 hs A w _ v B x ht hk hdep
    (by unfold App.srcs; simp [hne.1, hne.2, hl, (implicit_not_module _ x hx).1])

end

/-! ## The server -/

/-- The parts of the rendering of an instance on the server. -/
inductive Mark where
  | script (i : Nat)
  | run (i : Nat) (r : RStmt)
  | template (i : Nat)
deriving DecidableEq, Repr

/-- The marks of a list of events: the starts of the instance scripts, the runs of the reactive
    statements, and the evaluations of the templates. -/
def marks (T : List Ev) : List Mark :=
  T.filterMap fun
    | .script i => some (.script i)
    | .run i r => some (.run i r)
    | .template i _ => some (.template i)
    | _ => none

theorem marks_append (T U : List Ev) : marks (T ++ U) = marks T ++ marks U := by
  simp [marks]

section
variable {app : App}

theorem setSrc_marks (w : Who) (s : Src) (v : Val) (st : St) :
    marks (app.setSrc w s v st).trace = marks st.trace := by
  unfold App.setSrc; split
  · rfl
  · simp [marks]

theorem execTop_marks (w : Who) (i : Nat) (s : Stmt) (st : St) :
    marks (app.execTop w i s st).trace = marks st.trace :=
  execTop_pres (Q := fun st' => marks st'.trace = marks st.trace)
    (fun s v _ h => by rw [setSrc_marks]; exact h)
    (fun k v st' h => by rw [← h]; simp [emit, marks]) s st rfl

theorem syncAll_marks (i : Nat) (st : St) : marks (app.syncAll i st).trace = marks st.trace := by
  unfold App.syncAll
  generalize app.unbound i = l
  induction l generalizing st with
  | nil => rfl
  | cons q l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    unfold App.syncProp
    split
    · rw [setSrc_marks]; simp [marks]
    · rfl

/-- **Server rendering** (legacy.reactive.server, legacy.reactive.break). In the rendering of an
    application, each instance starts its instance script, then runs its reactive statements, each
    exactly once and in the order of OrderReactiveStatements (whatever a statement does: also when
    one before it ended with `break $`, or changed a dependency of one that had run), and then
    evaluates its template. -/
theorem server_events (app : App) :
    marks app.server.trace =
      app.ids.flatMap fun i => .script i :: ((app.order i).map (.run i) ++ [.template i]) := by
  have hruns : ∀ (i : Nat) (l : List RStmt) (st : St),
      marks (l.foldl (app.runServer i) st).trace = marks st.trace ++ l.map (.run i) := by
    intro i l
    induction l with
    | nil => intro st; simp
    | cons r l ih =>
      intro st
      simp only [List.foldl_cons]
      rw [ih]
      unfold App.runServer
      rw [execTop_marks]
      simp [emit, marks_append]
      rfl
  have : ∀ (l : List Nat) (st : St), marks (l.foldl app.serverInst st).trace =
      marks st.trace ++ l.flatMap fun i => .script i :: ((app.order i).map (.run i) ++ [.template i]) := by
    intro l
    induction l with
    | nil => intro st; simp
    | cons i l ih =>
      intro st
      simp only [List.foldl_cons]
      rw [ih]
      unfold App.serverInst
      simp only [emit, marks_append, hruns]
      unfold App.runScript
      rw [execTop_marks]
      simp only [emit, marks_append, syncAll_marks]
      simp [marks]
  exact (this app.ids app.start).trans (by simp [App.start, marks])

/-- What an execution records comes after what was recorded before, and contains no mark. -/
theorem execTop_append (w : Who) (i : Nat) (s : Stmt) (st : St) :
    ∃ F, (app.execTop w i s st).trace = st.trace ++ F ∧ marks F = [] := by
  refine execTop_pres (Q := fun st' => ∃ F, st'.trace = st.trace ++ F ∧ marks F = []) ?_ ?_ s st
    ⟨[], by simp, rfl⟩
  · rintro s v st' ⟨F, hF, hm⟩
    unfold App.setSrc
    split
    · exact ⟨F, hF, hm⟩
    · exact ⟨F ++ [.chg w s v], by simp [hF], by rw [marks_append, hm]; rfl⟩
  · rintro k v st' ⟨F, hF, hm⟩
    exact ⟨F ++ [.log i k v], by simp [emit, hF], by rw [marks_append, hm]; rfl⟩

/-- **After the script and before the template** (legacy.reactive.server). The rendering of
    instance `i` first executes all the other statements of the instance script; then come the runs
    of the reactive statements in order, each one followed by the changes and the output of its own
    body only; then the template is evaluated, with the values that the statements left. -/
theorem server_inst (st : St) (i : Nat) :
    ∃ Ss : List (List Ev), Ss.length = (app.order i).length ∧ (∀ S ∈ Ss, marks S = []) ∧
      (app.serverInst st i).trace =
        (app.runScript i (app.syncAll i st)).trace ++
          (List.zipWith (fun r S => .run i r :: S) (app.order i) Ss).flatten ++
          [.template i (app.shown i (app.serverInst st i).env)] := by
  have key : ∀ (l : List RStmt) (st : St), ∃ Ss : List (List Ev), Ss.length = l.length ∧
      (∀ S ∈ Ss, marks S = []) ∧ (l.foldl (app.runServer i) st).trace =
        st.trace ++ (List.zipWith (fun r S => Ev.run i r :: S) l Ss).flatten := by
    intro l
    induction l with
    | nil => intro st; exact ⟨[], rfl, by simp, by simp⟩
    | cons r l ih =>
      intro st
      obtain ⟨F, hF, hm⟩ := execTop_append (app := app) (.script i) i (app.body i r) (emit (.run i r) st)
      obtain ⟨Ss, hl, hms, ht⟩ := ih (app.runServer i st r)
      refine ⟨F :: Ss, by simp [hl], ?_, ?_⟩
      · intro S hS
        rcases List.mem_cons.mp hS with h | h
        · rw [h]; exact hm
        · exact hms S h
      · simp only [List.foldl_cons, ht, List.zipWith_cons_cons, List.flatten_cons]
        unfold App.runServer
        rw [hF]; simp [emit]
  obtain ⟨Ss, hl, hm, ht⟩ := key (app.order i) (app.runScript i (app.syncAll i st))
  refine ⟨Ss, hl, hm, ?_⟩
  unfold App.serverInst
  simp only [emit, ht]

/-- **Exactly once on the server** (legacy.reactive.server). In a component that the compiler
    accepts, the runs of an instance in `server_events` are each of its reactive statements, once. -/
theorem server_once (app : App) {i : Nat} (hi : i < app.insts.length) {o : List RStmt}
    (ho : orderReactiveStatements (app.rstmts i) = .ok o) :
    ∀ r ∈ app.rstmts i, (marks app.server.trace).count (.run i r) = 1 := by
  intro r hr
  rw [server_events]
  have hord : app.order i = o := by unfold App.order; rw [ho]
  obtain ⟨hnd, hmem⟩ := order_perm ho
  have hone : ∀ j, (Mark.script j :: ((app.order j).map (Mark.run j) ++ [Mark.template j])).count
      (Mark.run i r) = if j = i then 1 else 0 := by
    intro j
    simp only [List.count_cons, List.count_append, List.count_nil]
    have hz : j ≠ i → ((app.order j).map (Mark.run j)).count (Mark.run i r) = 0 := by
      intro hne
      rw [List.count_eq_zero]
      intro h
      obtain ⟨r', _, he⟩ := List.mem_map.mp h
      cases he; exact hne rfl
    by_cases hj : j = i
    · subst hj
      have hinj : ∀ (l : List RStmt), l.Nodup → r ∈ l → (l.map (Mark.run j)).count (Mark.run j r) = 1 := by
        intro l
        induction l with
        | nil => intro _ h; exact absurd h List.not_mem_nil
        | cons a l ih =>
          intro hnd hm
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.count_cons]
          by_cases e : a = r
          · subst e
            have : (l.map (Mark.run j)).count (Mark.run j a) = 0 := by
              rw [List.count_eq_zero]
              intro h
              obtain ⟨r', hr', he⟩ := List.mem_map.mp h
              cases he; exact hnd'.1 hr'
            simp [this]
          · have hm' : r ∈ l := by
              rcases List.mem_cons.mp hm with h | h
              · exact absurd h.symm e
              · exact h
            simp [ih hnd'.2 hm', e]
      rw [hord, hinj o hnd ((hmem r).mpr hr)]
      simp
    · simp [hz hj, hj]
  have hsum : ∀ (l : List Nat), l.Nodup → (l.flatMap fun i =>
      Mark.script i :: ((app.order i).map (Mark.run i) ++ [Mark.template i])).count (Mark.run i r) =
        if i ∈ l then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons j l ih =>
      intro hnd
      have hnd' := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.count_append, hone j, ih hnd'.2]
      by_cases e : j = i
      · subst e; simp [hnd'.1]
      · simp [e, Ne.symm e]
  rw [hsum app.ids List.nodup_range]
  simp [App.ids, hi]

end

end SvelteLegacy.Pkg91AnnexBLegacy06
