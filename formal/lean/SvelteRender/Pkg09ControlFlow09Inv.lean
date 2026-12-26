/-
  Annex D.6 (SvelteRender), work package 09-control-flow-09: the invariants of the await block
  machine (sec-createawaitblock).

  `T s s'` is what every part of a step preserves: runs that are not current stay so, settled runs
  stay settled, the pending fragment is not created for a settled run, and the structural invariant
  `J` and the correctness `D` of the content hold after it if they held before. `W` says that the
  current run, while its thenable has not settled, shows the pending fragment or has a waiting task
  that will show it.
-/
import SvelteRender.Pkg09ControlFlow09

namespace SvelteRender.Pkg09ControlFlow09

open SvelteCore SvelteRender

set_option autoImplicit false

/-! ## Observations on the events -/

/-- The runs of the block effect with the values of the expression, in order. -/
def rans {V : Type} (l : List (Ev V)) : List (Nat × V) :=
  l.filterMap fun | .ran r v => some (r, v) | _ => none

/-- The calls of `then`, in order: the run whose callbacks are the arguments, and the thenable. -/
def calls {V : Type} (l : List (Ev V)) : List (Nat × V) :=
  l.filterMap fun | .callThen r v => some (r, v) | _ => none

/-- No exception is propagating, no evaluation was outside the model, and every exception that has
    left the runtime did so before the latest evaluation of the expression of the block: earlier
    ones, such as the reason of an earlier rejection that nothing handled, do not matter. -/
def Clean {V : Type} (s : St V) : Prop :=
  s.exn = none ∧ s.fault = none ∧
    ∀ l1 e l2, s.log = l1 ++ .thrown e :: l2 → rans l2 ≠ []

/-- A state without exceptions is `Clean`. -/
theorem Clean.of_none {V : Type} {s : St V} (h1 : s.exn = none) (h2 : s.fault = none)
    (h3 : ∀ e, .thrown e ∉ s.log) : Clean s :=
  ⟨h1, h2, fun l1 e l2 h => absurd (by rw [h]; simp) (h3 e)⟩

section
variable {V : Type} (S : Sys V)

/-- Whether IsThenable is true for a value. -/
def thenable (v : V) : Bool :=
  match isThenable S.C S.T v with
  | .ok b => b
  | .error _ => false

/-- No boundary in the content of a clause shows its `failed` snippet: the content of the clauses
    has no exceptions that a boundary inside the clause handles. `calm_of_plain` proves it for
    clauses without boundaries, components, render tags and each blocks. The denotation `render` of a boundary
    that has failed is another one than what it shows until it is reset
    (`SvelteRender.update_view`). -/
structure Calm : Prop where
  mount : ∀ (st : AwaitState V) g p sc c, mount S.P S.C g S.fuel p sc (S.B.body st) = .ok c → Inst.healthyL c = true
  update : ∀ (st : AwaitState V) g p sc c0 c, WFs S.P (S.B.body st) c0 → Inst.healthyL c0 = true →
    update S.P S.C g S.fuel p sc (S.B.body st) c0 = .ok c → Inst.healthyL c = true

/-- The structural invariant (see the file header). -/
structure J (s : St V) : Prop where
  ran : ∀ r v, (r, v) ∈ rans s.log → r < s.next
  latest : ∀ r, s.current r = true → r < s.next ∧ ∀ r' v, (r', v) ∈ rans s.log → r' ≤ r
  settled : ∀ r, r ∈ s.settled → r < s.next
  calls : calls s.log = (rans s.log).filter (fun x => thenable S x.2)
  content : ∀ sl, s.slot = some sl →
    WFs S.P (S.B.body sl.st) sl.content ∧ (Calm S → Inst.healthyL sl.content = true)
  dead : s.live = false → s.slot = none
  seen : s.stale = false → s.seen = s.sc
  inval : s.inval = true → s.stale = true
  on : s.live = true → s.stale = false → isOn S.C s.sc S.frames = true

/-- The content of the slot is what the clause denotes for the current state of the component. -/
def D (s : St V) : Prop :=
  Calm S → ∀ sl, s.slot = some sl → Clean s → s.stale = false →
    clauseDoc S s.sc sl.st = .ok (Inst.viewL sl.content)

/-- `D` for a part of a step, in which an exception is still propagating. -/
def DP (s : St V) : Prop :=
  Calm S → ∀ sl, s.slot = some sl → s.exn = none → s.fault = none → s.stale = false →
    clauseDoc S s.sc sl.st = .ok (Inst.viewL sl.content)

/-- What every part of a step preserves (see the file header). -/
structure T (s s' : St V) : Prop where
  next : s.next ≤ s'.next
  cur : ∀ r, r < s.next → s'.current r = true → s.current r = true
  settled : ∀ r, r ∈ s.settled → r ∈ s'.settled
  log : ∃ l, s'.log = s.log ++ l ∧ ∀ r, .enter r 0 ∈ l → r ∉ s.settled
  j : J S s → J S s'
  d : J S s → DP S s → DP S s'

/-- The current run, unsettled, shows the pending fragment or its task is in `js` (await.pending). -/
def W (s : St V) (js : List (Job V)) : Prop :=
  Clean s → ∀ r, s.current r = true → r ∈ (calls s.log).map Prod.fst → r ∉ s.settled →
    (∃ sl, s.slot = some sl ∧ sl.st = .pending) ∨ .check r ∈ js

variable {S}

theorem T.refl (s : St V) : T S s s :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨[], by simp, by simp⟩, id, fun _ => id⟩

theorem DP.d {s : St V} (h : DP S s) : D S s := fun hC sl hsl hc hst => h hC sl hsl hc.1 hc.2.1 hst

theorem T.trans {a b c : St V} (h1 : T S a b) (h2 : T S b c) : T S a c := by
  refine ⟨Nat.le_trans h1.next h2.next,
    fun r hr hc => h1.cur r hr (h2.cur r (Nat.lt_of_lt_of_le hr h1.next) hc),
    fun r hr => h2.settled r (h1.settled r hr), ?_, fun hj => h2.j (h1.j hj),
    fun hj hd => h2.d (h1.j hj) (h1.d hj hd)⟩
  obtain ⟨l1, e1, p1⟩ := h1.log
  obtain ⟨l2, e2, p2⟩ := h2.log
  refine ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun r hr => ?_⟩
  rcases List.mem_append.mp hr with h | h
  · exact p1 r h
  · exact fun hs => p2 r h (h1.settled r hs)

theorem current_iff {s : St V} {r : Nat} :
    s.current r = true ↔ s.live = true ∧ s.latest = some r := by
  simp [St.current]

theorem live_iff {s : St V} : s.live = true ↔ s.status = .live := by
  unfold St.live
  cases s.status <;> simp

/-! ## Errors -/

/-- What reporting an error changes: the block is destroyed and its slot is empty, or nothing but
    the exception that propagates (or the mark of a construct outside the model). -/
structure Quiet (s s' : St V) : Prop where
  sc : s'.sc = s.sc
  seen : s'.seen = s.seen
  stale : s'.stale = s.stale
  inval : s'.inval = s.inval
  latest : s'.latest = s.latest
  settled : s'.settled = s.settled
  next : s'.next = s.next
  jobs : s'.jobs = s.jobs
  log : ∃ l, s'.log = s.log ++ l ∧ ∀ x ∈ l, ∃ e, x = Ev.handled e
  or : (s'.status = s.status ∧ s'.slot = s.slot ∧ (s'.exn.isSome ∨ s'.fault.isSome)) ∨
    (s'.live = false ∧ s'.slot = none) ∨ s' = s

theorem Quiet.refl (s : St V) : Quiet s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, .inr (.inr rfl)⟩

theorem reportAt_quiet : ∀ (fs : List Frame) (e : V) (s : St V), Quiet s (reportAt S fs e s)
  | [], e, s =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [reportAt], by simp⟩, .inl ⟨rfl, rfl, .inl rfl⟩⟩
  | .bound (some sid) b a :: rest, e, s => by
    unfold reportAt
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[.handled e], rfl, by simp⟩, .inr (.inl ⟨rfl, rfl⟩)⟩
    · rename_i e2 _
      have h := reportAt_quiet rest e2 { s with
        slot := none, gen := s.gen + 1, log := s.log ++ [.handled e], status := .failed e sid none rest }
      obtain ⟨l, hl, hx⟩ := h.log
      refine ⟨h.sc, h.seen, h.stale, h.inval, h.latest, h.settled, h.next, h.jobs,
        ⟨.handled e :: l, by rw [hl]; simp, ?_⟩, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact ⟨e, rfl⟩
        · exact hx x hx'
      · rcases h.or with ⟨h1, h2, _⟩ | h1 | h1
        · exact .inr (.inl ⟨by simp [St.live, h1], h2⟩)
        · exact .inr (.inl h1)
        · exact .inr (.inl ⟨by rw [h1]; rfl, by rw [h1]⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[.handled e], rfl, by simp⟩, .inr (.inl ⟨rfl, rfl⟩)⟩
  | .bound none b a :: rest, e, s => by unfold reportAt; exact reportAt_quiet rest e s
  | .frag b a :: rest, e, s => by unfold reportAt; exact reportAt_quiet rest e s
  | .elem _ _ _ b a :: rest, e, s => by unfold reportAt; exact reportAt_quiet rest e s
  | .cond _ _ b a :: rest, e, s => by unfold reportAt; exact reportAt_quiet rest e s

theorem report_quiet (e : V) (s : St V) : Quiet s (report S e s) := by
  unfold report
  split
  · exact reportAt_quiet _ _ _
  · exact .refl s

theorem failWith_quiet (e : Err V) (s : St V) : Quiet s (failWith S e s) := by
  cases e with
  | js v => exact report_quiet v s
  | model m =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [failWith], by simp⟩,
      .inl ⟨rfl, rfl, .inr rfl⟩⟩

theorem rans_append (a b : List (Ev V)) : rans (a ++ b) = rans a ++ rans b := by simp [rans]
theorem calls_append (a b : List (Ev V)) : calls (a ++ b) = calls a ++ calls b := by simp [calls]

theorem handled_rans {l : List (Ev V)} (h : ∀ x ∈ l, ∃ e, x = Ev.handled e) :
    rans l = [] ∧ calls l = [] := by
  constructor <;>
  · refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
    obtain ⟨e, rfl⟩ := h x hx
    rfl

theorem Quiet.live {s s' : St V} (q : Quiet s s') (h : s'.live = true) :
    s.live = true ∧ s'.slot = s.slot := by
  rcases q.or with ⟨h1, h2, _⟩ | ⟨h1, _⟩ | h1
  · exact ⟨by rw [← h]; simp [St.live, h1], h2⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; exact ⟨h, by rw [h1]⟩

theorem Quiet.t {s s' : St V} (q : Quiet s s') : T S s s' := by
  obtain ⟨l, hl, hx⟩ := q.log
  obtain ⟨hr0, hc0⟩ := handled_rans hx
  have hcur : ∀ r, s'.current r = true → s.current r = true := by
    intro r h
    obtain ⟨h1, h2⟩ := current_iff.mp h
    exact current_iff.mpr ⟨(q.live h1).1, by rw [← q.latest]; exact h2⟩
  have hrans : rans s'.log = rans s.log := by rw [hl, rans_append, hr0, List.append_nil]
  have hcalls : Pkg09ControlFlow09.calls s'.log = Pkg09ControlFlow09.calls s.log := by
    rw [hl, calls_append, hc0, List.append_nil]
  refine ⟨Nat.le_of_eq q.next.symm, fun r _ h => hcur r h, fun r h => by rw [q.settled]; exact h,
    ⟨l, hl, fun r h => ?_⟩, fun j => ?_, fun j d => ?_⟩
  · obtain ⟨e, he⟩ := hx _ h
    cases he
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrans, q.next]; exact j.ran
    · intro r h; rw [hrans, q.next]; exact j.latest r (hcur r h)
    · rw [q.settled, q.next]; exact j.settled
    · rw [hrans, hcalls]; exact j.calls
    · intro sl hsl
      rcases q.or with ⟨_, h2, _⟩ | ⟨_, h2⟩ | h1
      · exact j.content sl (by rw [← h2]; exact hsl)
      · rw [h2] at hsl; cases hsl
      · exact j.content sl (by rw [← h1]; exact hsl)
    · intro hd
      rcases q.or with ⟨h1, h2, _⟩ | ⟨_, h2⟩ | h1
      · rw [h2]; exact j.dead (by rw [← hd]; simp [St.live, h1])
      · exact h2
      · rw [h1] at hd ⊢; exact j.dead hd
    · rw [q.stale, q.seen, q.sc]; exact j.seen
    · rw [q.stale, q.inval]; exact j.inval
    · intro h; rw [q.stale, q.sc]; exact j.on (q.live h).1
  · intro hC sl hsl hx hf hst
    rcases q.or with ⟨_, _, h3⟩ | ⟨_, h2⟩ | h1
    · rcases h3 with h3 | h3
      · rw [hx] at h3; cases h3
      · rw [hf] at h3; cases h3
    · rw [h2] at hsl; cases hsl
    · rw [h1] at hsl hx hf hst ⊢; exact d hC sl hsl hx hf hst

/-- After an error no unsettled current run is left without an exception. -/
theorem Quiet.w {s s' : St V} (q : Quiet s s') (js : List (Job V)) (h : s' = s → W s js) : W s' js := by
  intro hc r hr
  rcases q.or with ⟨_, _, h3⟩ | ⟨h1, _⟩ | h1
  · rcases h3 with h3 | h3
    · rw [hc.1] at h3; cases h3
    · rw [hc.2.1] at h3; cases h3
  · rw [(current_iff.mp hr).1] at h1; cases h1
  · have := h h1
    rw [h1] at hc hr ⊢
    exact this hc r hr

/-! ## Selecting a branch -/

/-- What `build` gives: well-formed content whose DOM is the denotation of the clause. -/
theorem build_ok {s : St V} (j : J S s) {st : AwaitState V} {c : List (Inst V)}
    (h : build S s st = .ok c) :
    WFs S.P (S.B.body st) c ∧ (Calm S → Inst.healthyL c = true ∧
      clauseDoc S s.sc st = .ok (Inst.viewL c)) := by
  unfold build at h
  obtain ⟨site, h1, h⟩ := E.bind_ok h
  obtain ⟨sc, h2, h⟩ := E.bind_ok h
  have hdoc : clauseDoc S s.sc st = render S.P S.C S.fuel sc (S.B.body st) := by
    simp [clauseDoc, h1, h2, bind, Except.bind]
  have hm : mount S.P S.C s.gen S.fuel [0] sc (S.B.body st) = .ok c →
      WFs S.P (S.B.body st) c ∧ (Calm S → Inst.healthyL c = true ∧
        clauseDoc S s.sc st = .ok (Inst.viewL c)) := by
    intro h
    refine ⟨mount_wf _ _ _ _ _ _ _ _ h, fun hC => ⟨hC.mount st _ _ _ _ h, ?_⟩⟩
    rw [hdoc, ← mount_view S.P S.C s.gen, h]; rfl
  split at h
  · rename_i sl hsl
    split at h
    · rename_i hb
      obtain ⟨w, hh⟩ := j.content sl hsl
      have hbody : S.B.body sl.st = S.B.body st := by
        cases hs : sl.st <;> cases st <;> simp_all [AwaitState.branch, Block.body]
      rw [hbody] at w
      refine ⟨update_wf _ _ _ _ _ _ _ _ _ w h, fun hC => ⟨hC.update st _ _ _ _ _ w (hh hC) h, ?_⟩⟩
      rw [hdoc, ← update_view S.P S.C s.gen S.fuel [0] sc _ _ w (hh hC), h]; rfl
    · exact hm h
  · exact hm h

/-- `build` fails only as the clause does. -/
theorem build_isOk (hC : Calm S) {s : St V} (j : J S s) {st : AwaitState V} {d : List (Tree V)}
    (h : clauseDoc S s.sc st = .ok d) : ∃ c, build S s st = .ok c := by
  unfold clauseDoc at h
  obtain ⟨site, h1, h⟩ := E.bind_ok h
  obtain ⟨sc, h2, h⟩ := E.bind_ok h
  have hm : ∃ c, mount S.P S.C s.gen S.fuel [0] sc (S.B.body st) = .ok c := by
    rw [← mount_view S.P S.C s.gen S.fuel [0]] at h
    cases hc : mount S.P S.C s.gen S.fuel [0] sc (S.B.body st) with
    | ok c => exact ⟨c, rfl⟩
    | error e => rw [hc] at h; cases h
  unfold build
  simp only [h1, h2, bind, Except.bind]
  split
  · rename_i sl hsl
    split
    · rename_i hb
      obtain ⟨w, hh⟩ := j.content sl hsl
      have hbody : S.B.body sl.st = S.B.body st := by
        cases hs : sl.st <;> cases st <;> simp_all [AwaitState.branch, Block.body]
      rw [hbody] at w
      rw [← update_view S.P S.C s.gen S.fuel [0] sc _ _ w (hh hC)] at h
      cases hc : update S.P S.C s.gen S.fuel [0] sc (S.B.body st) sl.content with
      | ok c => exact ⟨c, rfl⟩
      | error e => rw [hc] at h; cases h
    · exact hm
  · exact hm

/-- `build` throws the exception that the denotation of the clause throws. -/
theorem build_error (hC : Calm S) {s : St V} (j : J S s) {st : AwaitState V} {e : Err V}
    (h : clauseDoc S s.sc st = .error e) : build S s st = .error e := by
  unfold clauseDoc at h
  unfold build
  cases h1 : siteScope S.C s.sc S.frames with
  | error e' => rw [h1] at h; cases h; rfl
  | ok site =>
    rw [h1] at h
    change (clauseScope S site st >>= fun s => render S.P S.C S.fuel s (S.B.body st)) = _ at h
    simp only [bind, Except.bind] at h ⊢
    cases h2 : clauseScope S site st with
    | error e' => rw [h2] at h; cases h; rfl
    | ok sc =>
      rw [h2] at h
      dsimp only at h ⊢
      have hm : mount S.P S.C s.gen S.fuel [0] sc (S.B.body st) = .error e := by
        rw [← mount_view S.P S.C s.gen S.fuel [0]] at h
        cases hc : mount S.P S.C s.gen S.fuel [0] sc (S.B.body st) with
        | ok c => rw [hc] at h; cases h
        | error e => rw [hc] at h; cases h; rfl
      split
      · rename_i sl hsl
        split
        · rename_i hb
          obtain ⟨w, hh⟩ := j.content sl hsl
          have hbody : S.B.body sl.st = S.B.body st := by
            cases hs : sl.st <;> cases st <;> simp_all [AwaitState.branch, Block.body]
          rw [hbody] at w
          rw [← update_view S.P S.C s.gen S.fuel [0] sc _ _ w (hh hC)] at h
          cases hc : update S.P S.C s.gen S.fuel [0] sc (S.B.body st) sl.content with
          | ok c => rw [hc] at h; cases h
          | error e => rw [hc] at h; cases h; rfl
        · exact hm
      · exact hm

/-- The state after a successful `select`. -/
def selected (s : St V) (r : Nat) (st : AwaitState V) (c : List (Inst V)) : St V :=
  { s with
    slot := some ⟨r, st, c⟩
    gen := s.gen + 1
    log := s.log ++ (if showsBranch s st.branch then [] else [.enter r st.branch]) }

theorem select_ok {s : St V} {r : Nat} {st : AwaitState V} {c : List (Inst V)}
    (h : build S s st = .ok c) : select S r st s = selected s r st c := by
  unfold select; rw [h]; rfl

theorem select_cases (s : St V) (r : Nat) (st : AwaitState V) :
    (∃ c, build S s st = .ok c ∧ select S r st s = selected s r st c) ∨
      ((∃ e, build S s st = .error e) ∧ Quiet s (select S r st s)) := by
  cases h : build S s st with
  | ok c => exact .inl ⟨c, rfl, select_ok h⟩
  | error e => exact .inr ⟨⟨e, rfl⟩, by unfold select; rw [h]; exact failWith_quiet e s⟩

theorem enter_log (s : St V) (r b : Nat) :
    rans (if showsBranch s b then [] else [Ev.enter (V := V) r b]) = [] ∧
      calls (if showsBranch s b then [] else [Ev.enter (V := V) r b]) = [] := by
  split <;> exact ⟨rfl, rfl⟩

theorem selected_t {s : St V} {r : Nat} {st : AwaitState V} {c : List (Inst V)}
    (h : build S s st = .ok c) (hl : s.live = true) (hp : st.branch = 0 → r ∉ s.settled) :
    T S s (selected s r st c) := by
  have e1 : rans (selected s r st c).log = rans s.log := by
    simp only [selected]; rw [rans_append, (enter_log s r _).1, List.append_nil]
  have e2 : calls (selected s r st c).log = calls s.log := by
    simp only [selected]; rw [calls_append, (enter_log s r _).2, List.append_nil]
  refine ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨_, rfl, ?_⟩, fun j => ?_, fun j _ => ?_⟩
  · intro r' h'
    split at h'
    · cases h'
    · simp only [List.mem_singleton, Ev.enter.injEq] at h'
      exact h'.1 ▸ hp h'.2.symm
  · obtain ⟨w, hh⟩ := build_ok j h
    refine ⟨by rw [e1]; exact j.ran, by rw [e1]; exact j.latest, j.settled,
      by rw [e1, e2]; exact j.calls, ?_, ?_, j.seen, j.inval, j.on⟩
    · intro sl hsl
      simp only [selected, Option.some.injEq] at hsl
      subst hsl
      exact ⟨w, fun hC => (hh hC).1⟩
    · intro hd
      have : s.live = false := hd
      rw [hl] at this; cases this
  · obtain ⟨_, hd⟩ := build_ok j h
    intro hC sl hsl _ _ _
    simp only [selected, Option.some.injEq] at hsl
    subst hsl
    exact (hd hC).2

theorem select_t (s : St V) (r : Nat) (st : AwaitState V) (hl : s.live = true)
    (hp : st.branch = 0 → r ∉ s.settled) : T S s (select S r st s) := by
  rcases select_cases (S := S) s r st with ⟨c, h, he⟩ | ⟨_, q⟩
  · rw [he]; exact selected_t h hl hp
  · exact q.t

/-! ## The parts of a run -/

/-- A part of a step without an evaluation of the expression keeps `D`. -/
theorem T.keep {s s' : St V} (t : T S s s') (h : rans s'.log = rans s.log) (j : J S s) (d : D S s) :
    D S s' := by
  intro hC sl hsl hc hst
  refine t.d j (fun hC sl hsl hx hf hst => d hC sl hsl ⟨hx, hf, fun l1 e l2 he hr => ?_⟩ hst)
    hC sl hsl hc.1 hc.2.1 hst
  obtain ⟨l, hl, _⟩ := t.log
  have hl0 : rans l = [] := by
    rw [hl, rans_append] at h
    exact List.append_right_eq_self.mp h
  exact hc.2.2 l1 e (l2 ++ l) (by rw [hl, he]; simp) (by rw [rans_append, hr, hl0]; rfl)

theorem Quiet.rans {s s' : St V} (q : Quiet s s') :
    Pkg09ControlFlow09.rans s'.log = Pkg09ControlFlow09.rans s.log := by
  obtain ⟨l, hl, hx⟩ := q.log
  rw [hl, rans_append, (handled_rans hx).1, List.append_nil]

theorem select_rans (s : St V) (r : Nat) (st : AwaitState V) :
    rans (select S r st s).log = rans s.log := by
  rcases select_cases (S := S) s r st with ⟨c, _, he⟩ | ⟨_, q⟩
  · rw [he]; simp only [selected]; rw [rans_append, (enter_log s r _).1, List.append_nil]
  · exact q.rans

theorem doCheck_rans (r : Nat) (s : St V) : rans (doCheck S r s).log = rans s.log := by
  unfold doCheck
  split
  · exact select_rans _ _ _
  · rfl

theorem settleCore_rans (r : Nat) (o : Outcome V) (s : St V) :
    rans (settleCore S r o s).log = rans s.log := by
  unfold settleCore
  split
  · cases o with
    | fulfilled v => exact select_rans _ _ _
    | rejected e =>
      dsimp only
      split
      · exact select_rans _ _ _
      · exact (report_quiet e _).rans
  · rfl

theorem doCheck_t (r : Nat) (s : St V) : T S s (doCheck S r s) := by
  unfold doCheck
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact select_t s r .pending (current_iff.mp h.1).1 (fun _ => h.2)
  · exact .refl s

/-- Marking the current run as settled. -/
theorem mark_t (s : St V) (r : Nat) (h : s.current r = true) :
    T S s { s with settled := r :: s.settled } := by
  refine ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => List.mem_cons_of_mem _ h,
    ⟨[], by simp, by simp⟩, fun j => ?_, fun _ d => d⟩
  refine ⟨j.ran, j.latest, ?_, j.calls, j.content, j.dead, j.seen, j.inval, j.on⟩
  intro r' h'
  rcases List.mem_cons.mp h' with rfl | h'
  · exact (j.latest _ h).1
  · exact j.settled r' h'

/-- Emptying the slot. -/
theorem clear_t (s : St V) : T S s { s with slot := none } := by
  refine ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨[], by simp, by simp⟩, fun j => ?_,
    fun _ _ _ sl h => by cases h⟩
  exact ⟨j.ran, j.latest, j.settled, j.calls, fun _ h => (by cases h), fun _ => rfl, j.seen, j.inval, j.on⟩

theorem settleCore_t (r : Nat) (o : Outcome V) (s : St V) :
    T S s (settleCore S r o s) := by
  unfold settleCore
  split
  · rename_i h
    have hl := (current_iff.mp h).1
    refine (mark_t s r h).trans ?_
    cases o with
    | fulfilled v => exact select_t _ r (.value v) hl (by simp [AwaitState.branch])
    | rejected e =>
      dsimp only
      split
      · exact select_t _ r (.rejected e) hl (by simp [AwaitState.branch])
      · exact (clear_t _).trans (report_quiet e _).t
  · exact .refl s

theorem runActs_t (r : Nat) : ∀ (as : List (Act V)) (s : St V),
    T S s (runActs S r as s)
  | [], s => .refl s
  | .settle o :: as, s => by
    unfold runActs
    dsimp only
    split
    · exact settleCore_t r o s
    · exact (settleCore_t r o s).trans (runActs_t r as _)
  | .throws e :: _, s => (report_quiet e s).t

/-- Changing only the microtasks, the promises and their reactions. -/
theorem jobs_t (s : St V) (js : List (Job V)) (ps : List (Nat × Outcome V)) (rs : List (Nat × Nat)) :
    T S s { s with jobs := js, proms := ps, regs := rs } :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, ⟨[], by simp, by simp⟩,
    fun j => ⟨j.ran, j.latest, j.settled, j.calls, j.content, j.dead, j.seen, j.inval, j.on⟩,
    fun _ d => d⟩

theorem register_eq (r : Nat) (v : V) (s : St V) :
    ∃ js rs, register S r v s = { s with jobs := s.jobs ++ js, regs := rs } := by
  unfold register
  split
  · exact ⟨[], _, by rw [List.append_nil]⟩
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨[], _, by rw [List.append_nil]⟩

theorem register_t (r : Nat) (v : V) (s : St V) : T S s (register S r v s) := by
  obtain ⟨js, rs, h⟩ := register_eq (S := S) r v s
  rw [h]
  exact jobs_t s _ s.proms rs

/-- The state in which the clauses of a run start: the run `r` is the latest. -/
def ran (s : St V) (v : V) : St V :=
  { s with latest := some s.next, next := s.next + 1, log := s.log ++ [.ran s.next v] }

/-- The state in which `then` is called. -/
def called (s : St V) (v : V) : St V :=
  { ran s v with log := (ran s v).log ++ [.callThen s.next v] }

theorem new_run {s s' : St V} (hs : s'.status = s.status) (hl : s'.latest = some s.next)
    (hr : ∃ l, s'.log = s.log ++ l ∧ (∀ r b, Ev.enter r b ∉ l) ∧ ∃ v, rans l = [(s.next, v)] ∧
      calls l = if thenable S v then [(s.next, v)] else [])
    (h : s'.next = s.next + 1) (h1 : s'.settled = s.settled) (h2 : s'.slot = s.slot)
    (h3 : s'.sc = s.sc) (h4 : s'.seen = s.seen) (h5 : s'.stale = s.stale) (h6 : s'.inval = s.inval)
    (h7 : s'.exn = s.exn) (h8 : s'.fault = s.fault) :
    T S s s' := by
  obtain ⟨l, hl', hen, v, hrl, hcl⟩ := hr
  have hlive : s'.live = s.live := by simp [St.live, hs]
  refine ⟨by omega, ?_, fun r hr => by rw [h1]; exact hr, ⟨l, hl', fun r hx => absurd hx (hen r 0)⟩,
    fun j => ?_, fun _ d => ?_⟩
  · intro r hr hc
    have := (current_iff.mp hc).2
    rw [hl] at this
    cases this
    exact absurd hr (Nat.lt_irrefl _)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r w hw
      rw [hl', rans_append, hrl] at hw
      rcases List.mem_append.mp hw with hw | hw
      · have := j.ran r w hw; omega
      · simp only [List.mem_singleton, Prod.mk.injEq] at hw; omega
    · intro r hc
      have := (current_iff.mp hc).2
      rw [hl] at this
      cases this
      refine ⟨by omega, fun r' w hw => ?_⟩
      rw [hl', rans_append, hrl] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact Nat.le_of_lt (j.ran r' w hw)
      · simp only [List.mem_singleton, Prod.mk.injEq] at hw; omega
    · intro r hr
      rw [h1] at hr
      have := j.settled r hr
      omega
    · rw [hl', rans_append, calls_append, hrl, hcl, List.filter_append, j.calls]
      by_cases ht : thenable S v = true <;> simp [ht]
    · rw [h2]; exact j.content
    · rw [h2, hlive]; exact j.dead
    · rw [h3, h4, h5]; exact j.seen
    · rw [h5, h6]; exact j.inval
    · rw [h3, h5, hlive]; exact j.on
  · intro hC sl hsl hx hf hst
    rw [h3]
    exact d hC sl (by rw [← h2]; exact hsl) (by rw [← h7]; exact hx) (by rw [← h8]; exact hf)
      (by rw [← h5]; exact hst)

theorem ran_t (s : St V) (v : V) (hv : thenable S v = false) : T S s (ran s v) := by
  exact new_run rfl rfl ⟨[.ran s.next v], rfl, by simp, v, rfl, by simp [hv, calls]⟩ rfl rfl rfl rfl
    rfl rfl rfl rfl rfl

theorem called_t (s : St V) (v : V) (hv : thenable S v = true) : T S s (called s v) := by
  exact new_run rfl rfl ⟨[.ran s.next v, .callThen s.next v], by simp [called, ran], by simp, v, rfl,
    by simp [hv, calls]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The state after the call of `then` and its callbacks. -/
def acted (S : Sys V) (s : St V) (v : V) : St V := runActs S s.next (S.T.acts v) (called s v)

theorem runThenable_eq (hyd : Bool) (s : St V) (v : V) :
    runThenable S hyd s.next v (ran s v) =
      if (acted S s v).exn.isSome || !(acted S s v).live then acted S s v
      else if hyd then doCheck S s.next (register S s.next v (acted S s v))
      else { register S s.next v (acted S s v) with
        jobs := (register S s.next v (acted S s v)).jobs ++ [.check s.next] } := rfl

theorem runThenable_t (hyd : Bool) (s : St V) (v : V) (hv : thenable S v = true) :
    T S s (runThenable S hyd s.next v (ran s v)) := by
  rw [runThenable_eq]
  have h1 : T S s (acted S s v) := (called_t s v hv).trans (runActs_t _ _ _)
  split
  · exact h1
  · split
    · exact h1.trans ((register_t _ _ _).trans (doCheck_t _ _))
    · exact h1.trans ((register_t _ _ _).trans (jobs_t _ _ _ _))

theorem runBlock_eq (hyd : Bool) (s : St V) :
    runBlock S hyd s = match (do S.C.eval (← siteScope S.C s.sc S.frames) S.B.e : R V V) with
      | .error e => failWith S e s
      | .ok v => match isThenable S.C S.T v with
        | .error e => failWith S e (ran s v)
        | .ok false => select S s.next (.value v) (ran s v)
        | .ok true => runThenable S hyd s.next v (ran s v) := by
  unfold runBlock; rfl

theorem runBlock_t (hyd : Bool) (s : St V) (hl : s.live = true) :
    T S s (runBlock S hyd s) := by
  rw [runBlock_eq]
  split
  · exact (failWith_quiet _ s).t
  · rename_i v _
    split
    · rename_i e he
      exact (ran_t s v (by simp [thenable, he])).trans (failWith_quiet e _).t
    · rename_i he
      exact (ran_t s v (by simp [thenable, he])).trans
        (select_t _ _ _ hl (by simp [AwaitState.branch]))
    · rename_i he
      exact runThenable_t hyd s v (by simp [thenable, he])

/-! ## The pending task -/

theorem doCheck_jobs (r : Nat) (s : St V) : (doCheck S r s).jobs = s.jobs := by
  unfold doCheck
  split
  · rcases select_cases (S := S) s r .pending with ⟨c, _, he⟩ | ⟨_, q⟩
    · rw [he]; rfl
    · exact q.jobs
  · rfl

/-- `select` for the pending fragment shows it, or destroys the block, or throws. -/
theorem select_pending_w (s : St V) (r : Nat) (js : List (Job V)) (hW : Quiet s (select S r .pending s) →
    select S r .pending s = s → W s js) : W (select S r .pending s) js := by
  rcases select_cases (S := S) s r .pending with ⟨c, _, he⟩ | ⟨_, q⟩
  · rw [he]
    exact fun _ _ _ _ _ => .inl ⟨_, rfl, rfl⟩
  · exact q.w js (hW q)

/-- An error of a live block destroys it, throws, or is outside the model. -/
theorem reportAt_ne : ∀ (fs : List Frame) (e : V) (s : St V), s.live = true →
    (reportAt S fs e s).live = false ∨ (reportAt S fs e s).exn.isSome
  | [], e, s, _ => .inr rfl
  | .bound (some sid) b a :: rest, e, s, _ => by
    unfold reportAt
    dsimp only
    split
    · exact .inl rfl
    · rename_i e2 _
      left
      cases hl : (reportAt S rest e2 { s with
        slot := none, gen := s.gen + 1, log := s.log ++ [.handled e],
        status := .failed e sid none rest }).live with
      | false => rfl
      | true => exact absurd ((reportAt_quiet rest e2 _).live hl).1 (by simp [St.live])
    · exact .inl rfl
  | .bound none b a :: rest, e, s, h => by unfold reportAt; exact reportAt_ne rest e s h
  | .frag b a :: rest, e, s, h => by unfold reportAt; exact reportAt_ne rest e s h
  | .elem _ _ _ b a :: rest, e, s, h => by unfold reportAt; exact reportAt_ne rest e s h
  | .cond _ _ b a :: rest, e, s, h => by unfold reportAt; exact reportAt_ne rest e s h

theorem failWith_ne (e : Err V) (s : St V) (h : s.live = true) (hc : Clean (failWith S e s)) :
    (failWith S e s).live = false := by
  cases e with
  | js v =>
    have hr : failWith S (.js v) s = reportAt S S.frames v s := by simp [failWith, report, h]
    rw [hr] at hc ⊢
    rcases reportAt_ne (S := S) S.frames v s h with h | h
    · exact h
    · rw [hc.1] at h; cases h
  | model m => have := hc.2.1; simp [failWith] at this

theorem failWith_w (e : Err V) (s : St V) (h : s.live = true) (js : List (Job V)) :
    W (failWith S e s) js := by
  intro hc r hr
  exact absurd (current_iff.mp hr).1 (by simp [failWith_ne e s h hc])

theorem select_error {s : St V} {r : Nat} {st : AwaitState V} {e : Err V}
    (h : build S s st = .error e) : select S r st s = failWith S e s := by
  unfold select; rw [h]

/-- The task of a run leaves nothing to wait for, for this run (await.pending). -/
theorem doCheck_w (r : Nat) (s : St V) (js : List (Job V)) (h : W s (.check r :: js)) :
    W (doCheck S r s) js := by
  unfold doCheck
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
    cases hb : build S s .pending with
    | ok c => rw [select_ok hb]; exact fun _ _ _ _ _ => .inl ⟨_, rfl, rfl⟩
    | error e => rw [select_error hb]; exact failWith_w e s (current_iff.mp hc.1).1 js
  · rename_i hc
    intro hcl r' hr' hca hse
    rcases h hcl r' hr' hca hse with h | h
    · exact .inl h
    · rcases List.mem_cons.mp h with h | h
      · cases h
        exact absurd (by simp [hr', hse]) hc
      · exact .inr h

/-- One task of the queue. -/
def checkJob (S : Sys V) (s : St V) : Job V → St V
  | .check r => doCheck S r s
  | _ => s

theorem runChecks_eq (s : St V) : runChecks S s =
    s.jobs.foldl (checkJob S) { s with jobs := s.jobs.filter (fun j => !j.isCheck) } := by
  unfold runChecks
  congr 1

theorem checkJob_t (s : St V) (j : Job V) : T S s (checkJob S s j) := by
  cases j <;> first | exact doCheck_t _ s | exact .refl s

theorem checkJob_jobs (s : St V) (j : Job V) : (checkJob S s j).jobs = s.jobs := by
  cases j <;> first | exact doCheck_jobs _ s | rfl

theorem foldChecks_t : ∀ (js : List (Job V)) (s : St V),
    T S s (js.foldl (checkJob S) s)
  | [], s => .refl s
  | j :: js, s => (checkJob_t s j).trans (foldChecks_t js _)

theorem foldChecks_jobs : ∀ (js : List (Job V)) (s : St V), (js.foldl (checkJob S) s).jobs = s.jobs
  | [], _ => rfl
  | j :: js, s => (foldChecks_jobs js _).trans (checkJob_jobs s j)

theorem foldChecks_w : ∀ (js : List (Job V)) (s : St V), W s js → W (js.foldl (checkJob S) s) []
  | [], _, h => h
  | .check r :: js, s, h => foldChecks_w js _ (doCheck_w r s js h)
  | .react r o :: js, s, h => foldChecks_w js _ (fun hc r' a b d => by
      rcases h hc r' a b d with h | h
      · exact .inl h
      · exact .inr (by simpa using h))
  | .flush :: js, s, h => foldChecks_w js _ (fun hc r' a b d => by
      rcases h hc r' a b d with h | h
      · exact .inl h
      · exact .inr (by simpa using h))

theorem foldChecks_rans : ∀ (js : List (Job V)) (s : St V),
    rans (js.foldl (checkJob S) s).log = rans s.log
  | [], _ => rfl
  | .check r :: js, s => (foldChecks_rans js _).trans (doCheck_rans r s)
  | .react _ _ :: js, s => foldChecks_rans js s
  | .flush :: js, s => foldChecks_rans js s

theorem runChecks_rans (s : St V) : rans (runChecks S s).log = rans s.log := by
  rw [runChecks_eq, foldChecks_rans]

theorem runChecks_t (s : St V) : T S s (runChecks S s) := by
  rw [runChecks_eq]
  exact (jobs_t s _ s.proms s.regs).trans (foldChecks_t _ _)

theorem runChecks_jobs (s : St V) :
    (runChecks S s).jobs = s.jobs.filter (fun j => !j.isCheck) := by
  rw [runChecks_eq, foldChecks_jobs]

theorem W.mono {s : St V} {js js' : List (Job V)} (h : W s js) (hs : ∀ j ∈ js, j ∈ js') : W s js' :=
  fun a b c d e => (h a b c d e).imp id (hs _)

theorem runChecks_w (s : St V) (h : W s s.jobs) : W (runChecks S s) [] := by
  rw [runChecks_eq]
  exact foldChecks_w _ _ h

/-- A run leaves the block with the pending fragment shown, or its task enqueued, unless its
    thenable has settled (sec-createawaitblock steps 8.c.v and 8.c.vi). -/
theorem runBlock_w (hyd : Bool) (s : St V) (hl : s.live = true) (j : J S s) :
    W (runBlock S hyd s) (runBlock S hyd s).jobs := by
  rw [runBlock_eq]
  split
  · exact failWith_w _ s hl _
  · rename_i v _
    split
    · rename_i e he
      exact failWith_w e (ran s v) hl _
    · rename_i he
      have hv : thenable S v = false := by simp [thenable, he]
      have hj := (ran_t s v hv).j j
      have hno : ∀ r, (ran s v).current r = true → r ∉ (calls (ran s v).log).map Prod.fst := by
        intro r hr hm
        have hr := (current_iff.mp hr).2
        simp only [ran, Option.some.injEq] at hr
        subst hr
        obtain ⟨⟨r', w⟩, hw, hr'⟩ := List.mem_map.mp hm
        simp only at hr'
        subst hr'
        rw [hj.calls] at hw
        obtain ⟨hw, ht⟩ := List.mem_filter.mp hw
        have : rans (ran s v).log = rans s.log ++ [(s.next, v)] := by
          simp only [ran]; rw [rans_append]; rfl
        rw [this] at hw
        rcases List.mem_append.mp hw with hw | hw
        · exact absurd (j.ran _ _ hw) (Nat.lt_irrefl _)
        · simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hw
          subst hw
          rw [hv] at ht; cases ht
      cases hb : build S (ran s v) (.value v) with
      | error e => rw [select_error hb]; exact failWith_w e (ran s v) hl _
      | ok c =>
        rw [select_ok hb]
        intro _ r hr hm
        refine absurd ?_ (hno r hr)
        have : calls (selected (ran s v) s.next (.value v) c).log = calls (ran s v).log := by
          simp only [selected]; rw [calls_append, (enter_log _ _ _).2, List.append_nil]
        rw [← this]; exact hm
    · rename_i he
      have hv : thenable S v = true := by simp [thenable, he]
      have ha : T S (called s v) (acted S s v) := runActs_t _ _ _
      rw [runThenable_eq]
      split
      · rename_i h
        intro hc r hr
        rcases Bool.or_eq_true _ _ |>.mp h with h | h
        · rw [hc.1] at h; cases h
        · rw [(current_iff.mp hr).1] at h; cases h
      · rename_i h
        have hcur : ∀ r, (acted S s v).current r = true → r = s.next := by
          intro r hr
          by_cases hlt : r < s.next
          · have := ha.cur r (Nat.lt_succ_of_lt hlt) hr
            have := (current_iff.mp this).2
            simp only [called, ran, Option.some.injEq] at this
            exact this.symm
          · have h1 := (ha.j ((called_t s v hv).j j)).latest r hr
            have h2 : (acted S s v).latest = some s.next := by
              exact runActs_latest _ _ _
            have := (current_iff.mp hr).2
            rw [h2] at this
            cases this; rfl
        obtain ⟨js, rs, hreg⟩ := register_eq (S := S) s.next v (acted S s v)
        split
        · apply doCheck_w
          rw [hreg]
          intro _ r hr _ _
          exact .inr (by rw [hcur r hr]; exact List.mem_cons_self ..)
        · rw [hreg]
          intro _ r hr _ _
          exact .inr (by rw [hcur r hr]; simp)
where
  select_latest (s : St V) (r : Nat) (st : AwaitState V) : (select S r st s).latest = s.latest := by
    rcases select_cases (S := S) s r st with ⟨c, _, he⟩ | ⟨_, q⟩
    · rw [he]; rfl
    · exact q.latest
  settleCore_latest (r : Nat) (o : Outcome V) (s : St V) :
      (settleCore S r o s).latest = s.latest := by
    unfold settleCore
    split
    · cases o with
      | fulfilled v => exact select_latest _ _ _
      | rejected e =>
        dsimp only
        split
        · exact select_latest _ _ _
        · exact (report_quiet e _).latest
    · rfl
  runActs_latest (r : Nat) : ∀ (as : List (Act V)) (s : St V), (runActs S r as s).latest = s.latest
    | [], _ => rfl
    | .settle o :: as, s => by
      unfold runActs
      dsimp only
      split
      · exact settleCore_latest r o s
      · exact (runActs_latest r as _).trans (settleCore_latest r o s)
    | .throws e :: _, s => (report_quiet e s).latest

end

end SvelteRender.Pkg09ControlFlow09
