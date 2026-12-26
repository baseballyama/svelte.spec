/-
  Annex D.1, package 06-props-09: the requirements inspect.trace.transparent, inspect.trace.label and
  inspect.trace.production, as theorems about every program and every history of the system of
  `Pkg06Props09.lean`.

  Clause references: sec-inspect-trace-runtime.
-/
import SvelteReactivity.Pkg06Props09Reqs
import SvelteReactivity.Pkg06Props09Trace

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg06Props08

variable {P : Type} [DecidableEq P]

/-! ### Transparency -/

/-- The program without `$inspect.trace`: each traced function is a function with the same body that is not traced,
  and its label is absent (inspect.trace.transparent). -/
def strip : Pg P → Pg P := mapPg .inspect (fun b _ k => .call b k)

/-- **Production mode and server rendering (inspect.trace.transparent, inspect.trace.production, inspect.trace.label).**
  For every program and every history: the memory, the sources, the effects with their dependencies, the effect tree
  and everything that an observer sees are those of the program without `$inspect.trace`, which does not contain the
  labels. Every value and exception of a traced function goes on into the rest of the program (`k`), so these are the
  same too (`trace_off_call`). -/
theorem trace_off (E : U P) (hm : E.mode.live = false) (n : Nat) (ts : List (Task P)) (s : S P) (hd : s.w.ders = []) :
    (history (E.map strip) n (ts.map (Task.map strip)) (s.mapMicro strip)).w = (history E n ts s).w ∧
    (history (E.map strip) n (ts.map (Task.map strip)) (s.mapMicro strip)).nodes = (history E n ts s).nodes := by
  refine R.eq (T := strip) (G := Labels Any) (history_sim (N := Any) (fun b => Labels.trivial _)
    (fun n _ => ⟨fun I k k' hk => ?_, fun b l b' l' k k' _ => ?_⟩) n ts (fun t _ => t.any) s _
    (R.start s (fun q _ => Labels.trivial q) hd))
  · exact inspect_cong (P := P) (E := E) (E' := E.map _) rfl rfl I hk
  · intro hb hl hk c s s' h
    have h1 := hb c s.begin s' (h.calls _ _ _ _)
    unfold runPg
    dsimp only
    rw [ite_eq_right (by simp [hm]), ← h1.1]
    exact hk _ c _ _ (h1.2.calls _ _ _ _)

/-- One call of a traced function outside development mode on the client has the completion of its body, and leaves
  the state of its body: neither the label nor the output does anything (inspect.trace.production,
  inspect.trace.label). -/
theorem trace_off_call (E : U P) (hm : E.mode.live = false) (L : Low P) (b l : Pg P) (c : Cur) (s : S P) :
    runPg E L (.traced b l .done) c s = ((runPg E L b c s.begin).1, (runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))) := by
  conv => lhs; unfold runPg
  dsimp only
  rw [ite_eq_right (by simp [hm])]
  rfl

theorem R.logl {A : List (Ev P) → Prop} {T : Pg P → Pg P} {G : Pg P → Prop} {s s' : S P} (h : R A T G s s') (e : TEv) : R A T G (s.log e) s' :=
  h.calls _ _ _ _

/-- A traced function as code without `$inspect.trace`: the function, and then, if it completed normally, the label in
  `untrack`; the value is that of the function (inspect.trace.transparent, inspect.trace.label). -/
def expose : Pg P → Pg P :=
  mapPg .inspect (fun b l k => .call b (fun r => match r with
    | .ok v => .untracked l (fun t => k (labelled (.ok v) t))
    | .error e => k (.error e)))

/-- **Development mode on the client, with any label (inspect.trace.transparent, inspect.trace.label).** For every
  program and every history, whatever the labels do (they may write state, create effects or throw): a program with
  traced functions does exactly the same as the program in which the label of each traced function is evaluated once,
  untracked, after the body, if the body completed normally. The effects of the label are the only addition. -/
theorem trace_exposed (E : U P) (hm : E.mode.live = true) (n : Nat) (ts : List (Task P)) (s : S P) (hd : s.w.ders = []) :
    (history (E.map expose) n (ts.map (Task.map expose)) (s.mapMicro expose)).w = (history E n ts s).w ∧
    (history (E.map expose) n (ts.map (Task.map expose)) (s.mapMicro expose)).nodes = (history E n ts s).nodes := by
  refine R.eq (T := expose) (G := Labels Any) (history_sim (N := Any) (fun b => Labels.trivial _)
    (fun n _ => ⟨fun I k k' hk => ?_, fun b l b' l' k k' _ => ?_⟩) n ts (fun t _ => t.any) s _
    (R.start s (fun q _ => Labels.trivial q) hd))
  · exact inspect_cong (P := P) (E := E) (E' := E.map _) rfl rfl I hk
  · intro hb hl hk c s s' h
    have h1 := hb c s.begin s' (h.calls _ _ _ _)
    unfold runPg
    dsimp only
    rw [← h1.1]
    replace h1 := h1.2
    revert h1
    generalize runPg E (lowN E n) b c s.begin = q
    generalize (runPg _ _ b' c s').2 = s1'
    obtain ⟨r, s1⟩ := q
    intro h1
    dsimp only at h1 ⊢
    cases r with
    | error e =>
      rw [ite_eq_right (by simp [isOk])]
      exact hk _ c _ _ (h1.logl _)
    | ok v =>
      rw [ite_eq_left (by simp [hm, isOk])]
      dsimp only
      have h2 := hl c _ _ (((h1.logl (.body s.calls true)).logl (.label s.calls)).untr true)
      conv => arg 5; unfold runPg
      dsimp only
      rw [← h2.1, h1.mem]
      split
      · exact hk _ c _ _ ((h2.2.untr _).logl _)
      · exact hk _ c _ _ (h2.2.untr _)

/-! ### Labels whose side effects are output -/

/-- The label `l` completes normally wherever it is evaluated untracked, and the only thing that it does is to add
  events of a form `A`, for example lines on the console, to what an observer sees. It may read state. -/
def Neutral (E : U P) (A : List (Ev P) → Prop) (l : Pg P) : Prop :=
  ∀ (n : Nat) (c : Cur) (s : S P), s.w.h.untrack = true → s.w.ders = [] →
    ∃ v evs m tl, runPg E (lowN E n) l c s = (.ok v, { s with w := tr s.w (s.w.trace ++ evs), calls := m, tl := tl }) ∧ A evs

/-- The state after a label that adds only events is, but for the trace and the instrumentation, the state after the
  body (step 4 of sec-untrack). -/
theorem trace_back {T : Pg P → Pg P} (s : S P) (t t2 : List (Ev P)) (m2 : Nat) (tl2 : List TEv) (m : Nat) (tl : List TEv) (e e1 e2 : TEv) :
    (⟨tr s.w t, s.nodes, s.micro.map T, m, tl⟩ : S P) =
      let u := ((s.log e1).log e2).untr true
      let z := (S.untr { u with w := tr u.w (u.w.trace ++ t2), calls := m2, tl := tl2 } (s.log e1).w.h.untrack).log e
      ⟨tr z.w t, z.nodes, z.micro.map T, m, tl⟩ := by
  obtain ⟨⟨h, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := s
  cases h
  rfl

/-- **Every mode, labels that only write to the console (inspect.trace.transparent).** For every
  program and every history: the memory, the sources, the effects with their dependencies, the effect tree and the
  order of all events are those of the program without `$inspect.trace`; the events that the labels add are the only
  difference. -/
theorem trace_transparent (E : U P) (A : List (Ev P) → Prop) (n : Nat) (ts : List (Task P)) (s : S P)
    (hd : s.w.ders = []) (hB : ∀ b, Labels (Neutral E A) (E.B b)) (hts : ∀ t ∈ ts, t.Labels (Neutral E A)) (hq : ∀ q ∈ s.micro, Labels (Neutral E A) q) :
    ∃ t', (history (E.map strip) n (ts.map (Task.map strip)) (s.mapMicro strip)).w = tr (history E n ts s).w t' ∧
      Woven A (history E n ts s).w.trace t' ∧
      (history (E.map strip) n (ts.map (Task.map strip)) (s.mapMicro strip)).nodes = (history E n ts s).nodes := by
  have key : R A strip (Labels (Neutral E A)) (history E n ts s) (history (E.map strip) n (ts.map (Task.map strip)) (s.mapMicro strip)) := by
    refine history_sim (N := Neutral E A) hB (fun n _ => ⟨fun I k k' hk => ?_, fun b l b' l' k k' hN => ?_⟩) n ts hts s _ (R.start s hq hd)
    · exact inspect_cong (P := P) (E := E) (E' := E.map _) rfl rfl I hk
    · intro hb hl hk c s s' h
      have h1 := hb c s.begin s' (h.calls _ _ _ _)
      unfold runPg
      dsimp only
      rw [← h1.1]
      replace h1 := h1.2
      revert h1
      generalize runPg E (lowN E n) b c s.begin = q
      generalize (runPg _ _ b' c s').2 = s1'
      obtain ⟨r, s1⟩ := q
      intro h1
      dsimp only at h1 ⊢
      split
      · obtain ⟨t', m, tl, rfl, hw, hG, hd⟩ := h1
        obtain ⟨v, evs, m2, tl2, hrun, hA⟩ := hN n c (((s1.log (.body s.calls (isOk r))).log (.label s.calls)).untr true) rfl hd
        rw [hrun]
        rw [ite_eq_left (show isOk (Except.ok v : Except Err (XJ P)) = true from rfl)]
        dsimp only [labelled]
        exact hk _ c _ _ ⟨t', m, tl, trace_back s1 t' _ _ _ m tl _ _ _, Woven.more hA hw, hG, hd⟩
      · exact hk _ c _ _ (h1.logl _)
  obtain ⟨t', m, tl, he, hw, _⟩ := key
  exact ⟨t', by rw [he], hw, by rw [he]⟩

/-! ### The label is untracked -/

/-- Every operation that the code `p` performs itself makes no tracked read while Untracking is true
  (sec-untrack, sec-get). -/
def Obeys : Pg P → Prop
  | .done _ => True
  | .op m k => (∀ h : H P, h.untrack = true → Prg.NoGet (m h)) ∧ ∀ r, Obeys (k r)
  | .say _ k => Obeys k
  | .inspect _ k => ∀ r, Obeys (k r)
  | .call b k => Obeys b ∧ ∀ r, Obeys (k r)
  | .traced b l k => Obeys b ∧ Obeys l ∧ ∀ r, Obeys (k r)
  | .untracked b k => Obeys b ∧ ∀ r, Obeys (k r)
  | .scope _ _ k => ∀ r, Obeys (k r)
  | .unowned _ k => ∀ r, Obeys (k r)
  | .effect _ k => ∀ r, Obeys (k r)
  | .destroy _ k => ∀ r, Obeys (k r)
  | .flush k => ∀ r, Obeys (k r)
  | .later _ k => Obeys k

theorem stopAll_reads (d : Nat → Cur → S P → Option Err × S P) : ∀ (as : List Nat) (c : Cur) (s : S P), (stopAll d as c s).2.w.reads = s.w.reads
  | [], _, _ => rfl
  | a :: as, c, s => by
    unfold stopAll
    split
    · rfl
    · exact (stopAll_reads d as c _).trans rfl

theorem notify_reads (E : U P) (L : Low P) (td : Bool) : ∀ (is : List Nat) (s : S P), (notify E L td is s).2.w.reads = s.w.reads
  | [], s => rfl
  | i :: is, s => by
    unfold notify
    split
    · exact notify_reads E L td is s
    · split
      · split
        · rfl
        · dsimp only
          split
          · exact stopAll_reads _ _ _ _
          · exact (notify_reads E L td is _).trans (stopAll_reads _ _ _ _)
      · exact notify_reads E L td is s

theorem opS_reads {α : Type} (E : U P) (L : Low P) (m : M P α) (c : Cur) (s : S P) (h : Prg.NoGet (m s.w.h)) : (opS E L m c s).2.w.reads = s.w.reads := by
  have h1 : (after E.C.E m s.w).reads = s.w.reads := by
    show s.w.reads ++ _ = s.w.reads
    rw [Prg.NoGet.tracked _ _ _ h, List.append_nil]
  unfold opS
  dsimp only
  split
  · exact h1
  · exact (notify_reads E L c.td _ _).trans h1

theorem evalI_quiet (E : U P) (c : Cur) (I : Inspect P) (s : S P) :
    (evalI E c I s).2.w.reads = s.w.reads ∧ (evalI E c I s).2.w.h.untrack = s.w.h.untrack := by
  have h : (evalInspect E.C I s.w).2.reads = s.w.reads ∧ (evalInspect E.C I s.w).2.h.untrack = s.w.h.untrack := by
    rw [evalInspect_run]; exact ⟨rfl, rfl⟩
  unfold evalI
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · dsimp only
        split
        · exact h
        · dsimp only; rw [unlink_h, unlink_reads]; exact h

/-- **Code that runs untracked adds no dependency (inspect.trace.label)**: the reads of the running reaction stay what
  they were, whatever the code calls, creates, destroys or flushes. -/
theorem untracked_reads (E : U P) (L : Low P) : ∀ (p : Pg P) (c : Cur) (s : S P), Obeys p → s.w.h.untrack = true →
    (runPg E L p c s).2.w.reads = s.w.reads ∧ (runPg E L p c s).2.w.h.untrack = true := by
  intro p
  induction p with
  | done r => exact fun c s _ hu => ⟨rfl, hu⟩
  | op m k ih =>
    intro c s ho hu
    have h := ih (opS E L m c s).1 c (opS E L m c s).2 (ho.2 _) hu
    exact ⟨h.1.trans (opS_reads E L m c s (ho.1 _ hu)), h.2⟩
  | say vs k ih => exact fun c s ho hu => ih c { s with w := { s.w with trace := s.w.trace ++ [.say vs s.w.h] } } ho hu
  | inspect I k ih =>
    intro c s ho hu
    have h1 := evalI_quiet E c I s
    have h := ih (evalI E c I s).1 c (evalI E c I s).2 (ho _) (h1.2.trans hu)
    exact ⟨h.1.trans h1.1, h.2⟩
  | call b k ihb ihk =>
    intro c s ho hu
    have h1 := ihb c s ho.1 hu
    have h := ihk (runPg E L b c s).1 c (runPg E L b c s).2 (ho.2 _) h1.2
    exact ⟨h.1.trans h1.1, h.2⟩
  | traced b l k ihb ihl ihk =>
    intro c s ho hu
    have h1 := ihb c s.begin ho.1 hu
    unfold runPg
    dsimp only
    split
    · have h2 := ihl c ((((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls)).untr true) ho.2.1 rfl
      have h3 := ihk (labelled (runPg E L b c s.begin).1 (runPg E L l c ((((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls)).untr true)).1) c
      split
      · have h := h3 _ (ho.2.2 _) (show (((runPg E L l c ((((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls)).untr true)).2.untr
            (runPg E L b c s.begin).2.w.h.untrack).log (.out s.calls)).w.h.untrack = true from h1.2)
        exact ⟨h.1.trans (h2.1.trans h1.1), h.2⟩
      · have h := h3 _ (ho.2.2 _) (show ((runPg E L l c ((((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls)).untr true)).2.untr
            (runPg E L b c s.begin).2.w.h.untrack).w.h.untrack = true from h1.2)
        exact ⟨h.1.trans (h2.1.trans h1.1), h.2⟩
    · have h := ihk (runPg E L b c s.begin).1 c ((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))) (ho.2.2 _) h1.2
      exact ⟨h.1.trans h1.1, h.2⟩
  | untracked b k ihb ihk =>
    intro c s ho hu
    have h1 := ihb c (s.untr true) ho.1 rfl
    have h := ihk (runPg E L b c (s.untr true)).1 c ((runPg E L b c (s.untr true)).2.untr s.w.h.untrack) (ho.2 _) hu
    exact ⟨h.1.trans h1.1, h.2⟩
  | scope root b k _ ihk =>
    intro c s ho hu
    unfold runPg
    split
    · exact ihk _ c s (ho _) hu
    · dsimp only
      split
      · rename_i v _
        have hw : ((leave s (runPg E L b ⟨some s.nodes.length, c.td⟩ (s.push ⟨if root then .root else .comp, none, false, none⟩).free).2).attach s.nodes.length c.ae).w =
            (leave s (runPg E L b ⟨some s.nodes.length, c.td⟩ (s.push ⟨if root then .root else .comp, none, false, none⟩).free).2).w := upd_w _ _ _
        have h := ihk (.ok s.nodes.length) c _ (ho _) ((congrArg (·.h.untrack) hw).trans hu)
        exact ⟨h.1.trans (congrArg (·.reads) hw), h.2⟩
      · rename_i e _
        exact ihk _ c (leave s (L.destroy s.nodes.length c (leave s (runPg E L b ⟨some s.nodes.length, c.td⟩
          (s.push ⟨if root then .root else .comp, none, false, none⟩).free).2)).2) (ho _) hu
  | unowned b k _ ihk => exact fun c s ho hu => ihk _ c (leave s (runPg E L b ⟨none, c.td⟩ s.enterDer).2) (ho _) hu
  | effect b k ih =>
    intro c s ho hu
    unfold runPg
    split
    · exact ih _ c s (ho _) hu
    · split
      · exact ih _ c s (ho _) hu
      · exact ih _ c (newEffect c b s) (ho _) hu
  | destroy n k ih =>
    intro c s ho hu
    unfold runPg
    split
    · exact ih _ c s (ho _) hu
    · exact ih _ c (leave s (L.destroy n c s).2) (ho _) hu
  | flush k ih =>
    intro c s ho hu
    unfold runPg
    split
    · exact ih _ c s (ho _) hu
    · exact ih _ c (leave s (L.flush s).2) (ho _) hu
  | later q k _ ihk => exact fun c s ho hu => ihk c { s with micro := s.micro ++ [q] } ho hu

theorem runPg_done (E : U P) (L : Low P) (r : Except Err (XJ P)) (c : Cur) (s : S P) : runPg E L (.done r) c s = (r, s) := rfl

/-- **The label is evaluated untracked (inspect.trace.label, inspect.trace.transparent)**: after a call of a traced
  function, in every mode, the reaction that made the call has exactly the reads that the body made. -/
theorem label_untracked (E : U P) (L : Low P) (b l : Pg P) (c : Cur) (s : S P) (hl : Obeys l) :
    (runPg E L (.traced b l .done) c s).2.w.reads = (runPg E L b c s.begin).2.w.reads := by
  conv => lhs; unfold runPg
  dsimp only
  split
  · have h := untracked_reads E L l c ((((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls)).untr true) hl rfl
    split
    · rw [runPg_done]; exact h.1
    · rw [runPg_done]; exact h.1
  · rw [runPg_done]; rfl

/-! ### How often the label is evaluated -/

/-- **At most once, and exactly once after a normal completion (inspect.trace.label, inspect.trace.production).** In
  every history from the start, for every call `c` of a traced function, wherever it was made: its body ends once; its
  label is evaluated once if the body completed normally and the program runs in development mode on the client, and
  otherwise, so always in production and during server rendering, it is not evaluated; there is output at most when the
  label was evaluated. -/
theorem label_count (E : U P) (n : Nat) (ts : List (Task P)) (h : H P) (σ : Nat → SV P) (c : Nat) :
    let z := history E n ts (S.init h σ)
    (c < z.calls → z.tl.count (.call c) = 1 ∧ z.tl.count (.body c true) + z.tl.count (.body c false) = 1) ∧
    z.tl.count (.label c) = (if E.mode.live then z.tl.count (.body c true) else 0) ∧
    z.tl.count (.label c) ≤ 1 ∧ z.tl.count (.out c) ≤ z.tl.count (.label c) := by
  obtain ⟨_, l, h1, h2⟩ := history_calls E n ts (S.init h σ)
  dsimp only
  rw [show (history E n ts (S.init h σ)).tl = l from h1]
  refine ⟨h2.ends c (Nat.zero_le _), h2.label c, ?_, h2.out c⟩
  rw [h2.label c]
  split
  · by_cases hc : c < (history E n ts (S.init h σ)).calls
    · have := (h2.ends c (Nat.zero_le _) hc).2; omega
    · rw [count_out h2.num (e := .body c true) (by simp only [TEv.num]; omega)]; omega
  · omega

/-- **No output in production mode (inspect.trace.production)**, and none during server rendering: no label is
  evaluated and nothing is written for a trace. -/
theorem trace_silent (E : U P) (hm : E.mode.live = false) (n : Nat) (ts : List (Task P)) (s : S P) :
    ∃ l, (history E n ts s).tl = s.tl ++ l ∧ ∀ c, TEv.label c ∉ l ∧ TEv.out c ∉ l := by
  obtain ⟨_, l, h1, h2⟩ := history_calls E n ts s
  have h3 : ∀ c, l.count (.label c) = 0 := fun c => by rw [h2.label c, hm]; rfl
  exact ⟨l, h1, fun c => ⟨List.count_eq_zero.mp (h3 c), List.count_eq_zero.mp (Nat.le_zero.mp (h3 c ▸ h2.out c))⟩⟩

/-- The events of a call whose body completes normally contain the end of the body. -/
theorem body_logged (E : U P) (hm : E.mode.live = true) (n : Nat) (b l : Pg P) (k : Except Err (XJ P) → Pg P) (c : Cur) (s : S P)
    (hr : isOk (runPg E (lowN E n) b c s.begin).1 = true) :
    ∃ e1 e2, (runPg E (lowN E n) (.traced b l k) c s).2.tl = s.tl ++ e1 ++ .body s.calls true :: e2 ∧
      s.calls < (runPg E (lowN E n) (.traced b l k) c s).2.calls := by
  have hL := lowN_counted E n
  obtain ⟨m0, e1, k1, _⟩ := runPg_calls E hL b c s.begin
  unfold runPg
  dsimp only
  rw [ite_eq_left (by simp [hm, hr]), hr]
  obtain ⟨m1, e2, k2, _⟩ := runPg_calls E hL l c ((((runPg E (lowN E n) b c s.begin).2.log (.body s.calls true)).log (.label s.calls)).untr true)
  revert m0 k1 m1 k2
  generalize runPg E (lowN E n) b c s.begin = q
  intro m0 k1
  generalize runPg E (lowN E n) l c (((q.2.log (.body s.calls true)).log (.label s.calls)).untr true) = t
  intro m1 k2
  have m0' : s.calls + 1 ≤ q.2.calls := m0
  have m1' : q.2.calls ≤ t.2.calls := m1
  have k1' : q.2.tl = s.tl ++ [.call s.calls] ++ e1 := k1
  have k2' : t.2.tl = q.2.tl ++ [.body s.calls true] ++ [.label s.calls] ++ e2 := k2
  split
  · obtain ⟨m3, e3, k3, _⟩ := runPg_calls E hL (k (labelled q.1 t.1)) c ((t.2.untr (q.2.log (.body s.calls true)).w.h.untrack).log (.out s.calls))
    have m3' : t.2.calls ≤ _ := m3
    refine ⟨.call s.calls :: e1, .label s.calls :: (e2 ++ .out s.calls :: e3), ?_, by omega⟩
    rw [k3, show ((t.2.untr (q.2.log (.body s.calls true)).w.h.untrack).log (.out s.calls)).tl = t.2.tl ++ [.out s.calls] from rfl, k2', k1']
    simp
  · obtain ⟨m3, e3, k3, _⟩ := runPg_calls E hL (k (labelled q.1 t.1)) c (t.2.untr (q.2.log (.body s.calls true)).w.h.untrack)
    have m3' : t.2.calls ≤ _ := m3
    refine ⟨.call s.calls :: e1, .label s.calls :: (e2 ++ e3), ?_, by omega⟩
    rw [k3, show (t.2.untr (q.2.log (.body s.calls true)).w.h.untrack).tl = t.2.tl from rfl, k2', k1']
    simp

/-- **One call whose body completes normally, in any state: its label is evaluated exactly once
  (inspect.trace.label).** -/
theorem label_once (E : U P) (hm : E.mode.live = true) (n : Nat) (b l : Pg P) (k : Except Err (XJ P) → Pg P) (c : Cur) (s : S P)
    (hr : isOk (runPg E (lowN E n) b c s.begin).1 = true) :
    ∃ evs, (runPg E (lowN E n) (.traced b l k) c s).2.tl = s.tl ++ evs ∧ evs.count (.label s.calls) = 1 := by
  obtain ⟨_, evs, h1, h2⟩ := runPg_calls E (lowN_counted E n) (.traced b l k) c s
  obtain ⟨e1, e2, h3, h4⟩ := body_logged E hm n b l k c s hr
  refine ⟨evs, h1, ?_⟩
  have he : evs = e1 ++ .body s.calls true :: e2 := by
    rw [h1, List.append_assoc] at h3; exact List.append_cancel_left h3
  have hpos : 0 < evs.count (.body s.calls true) := List.count_pos_iff.mpr (by rw [he]; simp)
  have hone := (h2.ends s.calls (Nat.le_refl _) h4).2
  rw [h2.label, hm]
  simp only [↓reduceIte]
  omega

/-- The code always completes normally, as the body of an `async` function up to its first `await` does, which returns
  the promise, also where the code of the function throws (inspect.trace.label). -/
def Returns : Pg P → Prop
  | .done r => isOk r = true
  | .op _ k => ∀ r, Returns (k r)
  | .say _ k => Returns k
  | .inspect _ k => ∀ r, Returns (k r)
  | .call _ k => ∀ r, Returns (k r)
  | .traced _ _ k => ∀ r, Returns (k r)
  | .untracked _ k => ∀ r, Returns (k r)
  | .scope _ _ k => ∀ r, Returns (k r)
  | .unowned _ k => ∀ r, Returns (k r)
  | .effect _ k => ∀ r, Returns (k r)
  | .destroy _ k => ∀ r, Returns (k r)
  | .flush k => ∀ r, Returns (k r)
  | .later _ k => Returns k

theorem Returns.run (E : U P) (L : Low P) : ∀ (p : Pg P) (c : Cur) (s : S P), Returns p → isOk (runPg E L p c s).1 = true := by
  intro p
  induction p with
  | done r => exact fun c s h => h
  | op m k ih => exact fun c s h => ih _ c _ (h _)
  | say vs k ih => exact fun c s h => ih c _ h
  | inspect I k ih => exact fun c s h => ih _ c _ (h _)
  | call b k _ ihk => exact fun c s h => ihk _ c _ (h _)
  | traced b l k _ _ ihk =>
    intro c s h; unfold runPg; dsimp only
    split <;> exact ihk _ c _ (h _)
  | untracked b k _ ihk => exact fun c s h => ihk _ c _ (h _)
  | scope root b k _ ihk =>
    intro c s h; unfold runPg
    split
    · exact ihk _ c _ (h _)
    · dsimp only; split <;> exact ihk _ c _ (h _)
  | unowned b k _ ihk => exact fun c s h => ihk _ c _ (h _)
  | effect b k ih =>
    intro c s h; unfold runPg
    split
    · exact ih _ c _ (h _)
    · split <;> exact ih _ c _ (h _)
  | destroy n k ih => intro c s h; unfold runPg; split <;> exact ih _ c _ (h _)
  | flush k ih => intro c s h; unfold runPg; split <;> exact ih _ c _ (h _)
  | later q k _ ihk => exact fun c s h => ihk c _ h

/-- **An `async` function (inspect.trace.label)**: each call evaluates the label exactly once, when the body returns its
  promise, also if the promise will be rejected; what follows the first `await` is a microtask (`Pg.later`). -/
theorem label_async (E : U P) (hm : E.mode.live = true) (n : Nat) (b l : Pg P) (k : Except Err (XJ P) → Pg P) (c : Cur) (s : S P)
    (hb : Returns b) :
    ∃ evs, (runPg E (lowN E n) (.traced b l k) c s).2.tl = s.tl ++ evs ∧ evs.count (.label s.calls) = 1 :=
  label_once E hm n b l k c s (Returns.run E (lowN E n) b c s.begin hb)

end SvelteReactivity.Pkg06Props09
