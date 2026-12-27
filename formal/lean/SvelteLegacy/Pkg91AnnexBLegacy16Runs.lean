/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): the runs of a batch and the calls that they log; and
  the effects whose recorded signals are all up to date.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy16Inv

namespace SvelteLegacy.Pkg91AnnexBLegacy16

open SvelteLegacy.LegacyFull (Phase setAt)
open Pkg91AnnexBLegacy07 (Val O seq)
open Pkg91AnnexBLegacy13

variable {p : Prog}

/-! ## The calls that the runs log -/

theorem plain_of {s : Src} (h1 : ∀ i x, s ≠ .prop i x) (h2 : ∀ i, s ≠ .ver i) (h3 : ∀ i, s ≠ .prev i) : Plain p s := by
  refine ⟨fun l hl hc => ?_, h3⟩
  rcases der_role (rders_der hl) with h | ⟨k, h⟩
  · exact h2 _ (hc.trans (tgt_ver h))
  · exact h1 _ _ (hc.trans (tgt_prop h))

theorem ensure_log (need : List Src) (m : Mem) : tagsOf (ensure p need m).env = tagsOf m.env := by
  unfold tagsOf logOf
  rw [(ensure_other (plain_of (by simp) (by simp) (by simp)) need m).1]

theorem wr_env (a : Option Nat) (ph : Phase) (st : St) (w : Src × Cell) :
    (wr p a ph st w).mem.env = Pkg91AnnexBLegacy13.upd st.mem.env w := by
  unfold wr
  split
  · rename_i h; exact (upd_same h).symm
  · exact assign_env _ _

theorem wrs_env (a : Option Nat) (ph : Phase) : ∀ (ws : W) (st : St),
    (ws.foldl (wr p a ph) st).mem.env = applyW st.mem.env ws
  | [], _ => rfl
  | w :: ws, st => by rw [List.foldl_cons, wrs_env a ph ws, wr_env, applyW_cons]

theorem doStep_tags (a : Option Nat) (ph : Phase) (tr : Bool) (st : St) (s : Step) :
    ∃ env, tagsOf env = tagsOf st.mem.env ∧ (doStep p a ph tr st s).mem.env = applyW env (s.writes env) :=
  ⟨_, ensure_log _ _, wrs_env _ _ _ _⟩

theorem doSteps_keep {a : Option Nat} {ph : Phase} {tr : Bool} : ∀ {ss : List Step} {st : St},
    (∀ s ∈ ss, ∀ env, ∀ w ∈ s.writes env, w.1 ≠ .log) →
      tagsOf (ss.foldl (doStep p a ph tr) st).mem.env = tagsOf st.mem.env
  | [], _, _ => rfl
  | s :: ss, st, h => by
    rw [List.foldl_cons, doSteps_keep fun x hx => h x (List.mem_cons_of_mem _ hx)]
    obtain ⟨env, h1, h2⟩ := doStep_tags (p := p) a ph tr st s
    rw [h2, tags_keep (h s List.mem_cons_self env), h1]

theorem stmtSteps_log {i : Nat} {ss : List Stmt} : ∀ s ∈ stmtSteps p i ss, ∀ env, ∀ w ∈ s.writes env, w.1 ≠ .log := by
  intro s h env w hw
  obtain ⟨st, _, rfl⟩ := List.mem_map.mp h
  exact (stmtW_free hw).2.2

theorem callSteps_tags {a : Option Nat} {ph : Phase} {tr : Bool} (i : Nat) (k : Kind) : ∀ (cbs : List CB) (n : Nat) (st : St),
    tagsOf ((callSteps p i k n cbs).foldl (doStep p a ph tr) st).mem.env = tagsOf st.mem.env ++ cbTags i k n cbs.length
  | [], n, st => by simp [callSteps, cbTags]
  | cb :: cbs, n, st => by
    simp only [callSteps, List.foldl_cons, List.foldl_append]
    rw [callSteps_tags i k cbs (n + 1), doSteps_keep stmtSteps_log]
    obtain ⟨env, h1, h2⟩ := doStep_tags (p := p) a ph tr st ⟨fun _ => cb.logs.flatMap (sig p i), logW (callOf p i k n cb)⟩
    rw [h2, tags_log, h1]
    simp [cbTags, callOf, Call.tag, List.range'_succ]

/-- **A run logs the calls of its callbacks**, each once, in order. -/
theorem run_tags {ph : Phase} {e : Nat} {l : Lab} (hd : l.role.isDer = false) (st : St) :
    tagsOf (run p ph e l st).mem.env = tagsOf st.mem.env ++ entryTags p .client l := by
  have hb : tagsOf (begin p e l st).mem.env = tagsOf st.mem.env := ensure_log _ _
  show tagsOf ((steps p l).foldl _ (begin p e l st)).mem.env = _
  rw [← hb]
  generalize begin p e l st = st1
  unfold steps entryTags
  cases hr : l.role
  case prop k => rw [hr] at hd; cases hd
  case ver => rw [hr] at hd; cases hd
  case script =>
    simp only [List.foldl_cons]
    rw [doSteps_keep]
    · obtain ⟨env, h1, h2⟩ := doStep_tags (p := p) (some e) ph (Role.tracks .script) st1
        ⟨fun _ => [], logW fun env => ⟨l.i, .script, 0, [], domOf env l.i⟩⟩
      rw [h2, tags_log, h1]; rfl
    · intro s hs env w hw
      simp only [List.mem_append, List.mem_map] at hs
      rcases hs with ⟨y, _, rfl⟩ | ⟨it, _, rfl⟩
      · simp only [implicitW, List.mem_singleton] at hw; subst hw; simp
      · exact (itemW_free hw).2.2
  case before => exact callSteps_tags _ _ _ _ _
  case mount => exact callSteps_tags _ _ _ _ _
  case after => exact callSteps_tags _ _ _ _ _
  all_goals
    dsimp only
    rw [doSteps_keep]
    · simp
    · intro s hs env w hw
      simp only [List.mem_singleton] at hs; subst hs
      exact (bodyL_free (by simp [hr]) hw).2.2

theorem run_hist {ph : Phase} {e : Nat} {l : Lab} (st : St) : ∃ env, (run p ph e l st).hist = (e, env) :: st.hist :=
  ⟨_, (doSteps_deps (p := p) (e := e) (ph := ph) (tr := Role.tracks l.role) (ss := steps p l) (st := begin p e l st)).1⟩

/-- The calls in the log of a state are those of the runs so far. -/
def Logged (p : Prog) (st : St) : Prop := tagsOf st.mem.env = st.hist.reverse.flatMap fun x => labTags p x.1

theorem logged_run {ph : Phase} {e : Nat} {l : Lab} (hl : lab p e = some l) (hd : l.role.isDer = false) {st : St}
    (h : Logged p st) : Logged p (run p ph e l st) := by
  obtain ⟨env, hh⟩ := run_hist (p := p) (ph := ph) (e := e) (l := l) st
  unfold Logged at h ⊢
  rw [run_tags hd, hh, h]
  simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show labTags p e = entryTags p .client l by unfold labTags; rw [show (p.entries .client)[e]? = some l from hl]]

theorem active_der {r : Role} (h : Role.active r = true) : r.isDer = false := by cases r <;> first | rfl | cases h

theorem logged_visit {ph : Phase} {e : Nat} {st : St} (h : Logged p st) : Logged p (visit p ph e st) := by
  have hc : Logged p (check p e st) := (ensure_log _ _).trans h
  unfold visit
  split
  · exact h
  · rename_i l hl
    split
    · rename_i ha
      simp only [Bool.and_eq_true] at ha
      split
      · exact logged_run hl (active_der ha.1) hc
      · exact hc
    · exact h

/-- **In every execution the log has the calls of the runs so far**, and nothing else. -/
theorem Exec.logged {u : Bool} {st : St} (h : Exec p u st) : Logged p st := by
  induction h with
  | mounted =>
    refine foldl_inv (Logged p) (fun st e h => ?_) _ _ rfl
    unfold create
    split
    · exact h
    · rename_i l hl
      split
      · exact h
      · rename_i hd
        rw [tabulate_eq]
        exact logged_run hl (by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hd; exact hd.1) h
  | event ev _ ih =>
    unfold Logged Pkg91AnnexBLegacy16.event at *
    rw [tabulate_eq, doSteps_keep stmtSteps_log, ih]
    have : ∀ (ss : List Step) (st : St), (ss.foldl (doStep p none .create false) st).hist = st.hist := by
      intro ss
      induction ss with
      | nil => intro _; rfl
      | cons s ss ih => intro st; rw [List.foldl_cons, ih]; exact (wrs_hist none .create _ _).1
    rw [this]
  | traverse e _ _ ih => exact logged_visit ih
  | between _ ih => exact ih
  | user e _ _ ih => exact logged_visit ih
  | endBatch _ ih => exact ih

/-- Between two states of an execution, `e` has run. -/
def Ran (e : Nat) (st st' : St) : Prop := ∃ T, st'.hist = T ++ st.hist ∧ ∃ x ∈ T, x.1 = e

/-- Between two states of an execution, `e` has not run. -/
def NotRan (e : Nat) (st st' : St) : Prop := ∃ T, st'.hist = T ++ st.hist ∧ ∀ x ∈ T, x.1 ≠ e

/-- **The callbacks are called**: every callback of the list, in order, one after the other. -/
def Called (p : Prog) (i : Nat) (k : Which) (st st' : St) : Prop :=
  ∃ A B, tagsOf st'.mem.env = tagsOf st.mem.env ++ A ++ cbTags i k.kind 0 (k.cbs p i).length ++ B

/-- **The callbacks are not called**. -/
def NotCalled (i : Nat) (k : Which) (st st' : St) : Prop :=
  ∃ T, tagsOf st'.mem.env = tagsOf st.mem.env ++ T ∧ ∀ t ∈ T, ¬ (t.1 = i ∧ t.2.1 = k.kind)

theorem Ran.called {u u' : Bool} {st st' : St} (h : Exec p u st) (h' : Exec p u' st') {e i : Nat} {k : Which}
    (ha : At p e i k.role) (hr : Ran e st st') : Called p i k st st' := by
  obtain ⟨T, h1, x, h2, rfl⟩ := hr
  obtain ⟨A, B, h3⟩ := List.append_of_mem h2
  refine ⟨B.reverse.flatMap fun x => labTags p x.1, A.reverse.flatMap fun x => labTags p x.1, ?_⟩
  rw [h'.logged, h.logged, h1, h3]
  simp [ha.tags]

theorem NotRan.called {u u' : Bool} {st st' : St} (h : Exec p u st) (h' : Exec p u' st') {i : Nat} {k : Which}
    (hr : ∃ T, st'.hist = T ++ st.hist ∧ ∀ x ∈ T, ¬ At p x.1 i k.role) : NotCalled i k st st' := by
  obtain ⟨T, h1, h2⟩ := hr
  refine ⟨T.reverse.flatMap fun x => labTags p x.1, by rw [h'.logged, h.logged, h1]; simp, fun t ht hc => ?_⟩
  obtain ⟨x, h3, h4⟩ := List.mem_flatMap.mp ht
  exact h2 x (List.mem_reverse.mp h3) (mem_labTags h4 hc.1 hc.2)

/-! ## The visit of an effect in a batch -/

/-- What steps of an execution other than a visit of `e` keep of effect `e`: what it has recorded, and its mark. No
    version becomes smaller. -/
structure Same (e : Nat) (st st' : St) : Prop where
  deps : st'.deps e = st.deps e
  snap : st'.snap e = st.snap e
  mark : st.mark e = true → st'.mark e = true
  le : ∀ s, st.mem.wv s ≤ st'.mem.wv s
  hist : NotRan e st st'

theorem Same.refl (e : Nat) (st : St) : Same e st st :=
  ⟨rfl, rfl, id, fun _ => Nat.le_refl _, [], rfl, fun _ h => by cases h⟩

theorem NotRan.trans {e : Nat} {a b c : St} : NotRan e a b → NotRan e b c → NotRan e a c
  | ⟨T, h1, h2⟩, ⟨T', h3, h4⟩ => ⟨T' ++ T, by rw [h3, h1, List.append_assoc], fun x hx =>
      (List.mem_append.mp hx).elim (h4 x) (h2 x)⟩

theorem Same.trans {e : Nat} {a b c : St} (h : Same e a b) (h' : Same e b c) : Same e a c :=
  ⟨h'.deps.trans h.deps, h'.snap.trans h.snap, h'.mark ∘ h.mark, fun s => Nat.le_trans (h.le s) (h'.le s),
    h.hist.trans h'.hist⟩

theorem same_fold {β : Type} {e : Nat} {f : St → β → St} (hf : ∀ st b, Same e st (f st b)) : ∀ (L : List β) (st : St),
    Same e st (L.foldl f st)
  | [], st => .refl e st
  | b :: L, st => (hf st b).trans (same_fold hf L _)

theorem same_wr (a : Option Nat) (ph : Phase) (e : Nat) (st : St) (w : Src × Cell) : Same e st (wr p a ph st w) := by
  obtain ⟨h1, h2, h3⟩ := wr_hist (p := p) a ph st w
  refine ⟨by rw [h2], by rw [h3], ?_, ?_, [], h1, fun _ h => by cases h⟩ <;> unfold wr <;> split
  · exact id
  · intro h; simp [h]
  · exact fun _ => Nat.le_refl _
  · exact write_le st.mem w

theorem same_doStep {a : Option Nat} {e : Nat} (hn : a ≠ some e) (ph : Phase) (tr : Bool) (st : St) (s : Step) :
    Same e st (doStep p a ph tr st s) := by
  unfold doStep
  refine Same.trans ?_ (same_fold (same_wr a ph e) _ _)
  refine ⟨?_, rfl, id, ensure_le _ _, [], rfl, fun _ h => by cases h⟩
  cases a with
  | none => rfl
  | some a =>
    dsimp only
    split
    · have : e ≠ a := fun hc => hn (by rw [hc])
      simp [setAt, this]
    · rfl

theorem same_run {j e : Nat} (hn : j ≠ e) (ph : Phase) (l : Lab) (st : St) : Same e st (run p ph j l st) := by
  have hne := hn.symm
  have h1 : Same e st (begin p j l st) :=
    ⟨by simp [begin, setAt, hne], rfl, by simp [begin, setAt, hne], ensure_le _ _, [_], rfl, by simpa using hn⟩
  have h2 := h1.trans (same_fold (same_doStep (p := p) (a := some j) (by simpa using hn) ph (Role.tracks l.role)) (steps p l) _)
  exact h2.trans ⟨rfl, ite_eq_right hne, id, fun _ => Nat.le_refl _, [], rfl, fun _ h => by cases h⟩

theorem same_check {j e : Nat} (hn : j ≠ e) (st : St) : Same e st (check p j st) :=
  ⟨rfl, rfl, by simp [check, setAt, hn.symm], ensure_le _ _, [], rfl, fun _ h => by cases h⟩

theorem same_visit {j e : Nat} (hn : j ≠ e) (ph : Phase) (st : St) : Same e st (visit p ph j st) := by
  unfold visit
  split
  · exact .refl e st
  · split
    · split
      · exact (same_check hn st).trans (same_run hn ph _ _)
      · exact same_check hn st
    · exact .refl e st

theorem same_event (e : Nat) (ev : Pkg91AnnexBLegacy13.Ev) (st : St) : Same e st (Pkg91AnnexBLegacy16.event p ev st) := by
  unfold Pkg91AnnexBLegacy16.event
  rw [tabulate_eq]
  exact same_fold (same_doStep (by simp) _ _) _ _

/-- Whether `e` runs at a visit. -/
theorem visit_runs {ph : Phase} {e : Nat} {l : Lab} (hl : lab p e = some l) (ha : Role.active l.role = true) (st : St) :
    (Ran e st (visit p ph e st) ↔ st.mark e = true ∧ changed (check p e st) e = true) ∧
      (Ran e st (visit p ph e st) ∨ NotRan e st (visit p ph e st)) := by
  have hno : ∀ {st' : St}, st'.hist = st.hist → ¬ Ran e st st' := by
    rintro st' h ⟨T, h1, x, h2, _⟩
    rw [h] at h1
    have := congrArg List.length h1
    simp only [List.length_append] at this
    have h3 : T = [] := List.length_eq_zero_iff.mp (by omega)
    subst h3; cases h2
  have hnr : ∀ {st' : St}, st'.hist = st.hist → NotRan e st st' := fun h => ⟨[], h, fun _ h => by cases h⟩
  unfold visit
  rw [hl]
  simp only [ha, Bool.true_and]
  cases hm : st.mark e
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
    exact ⟨hno rfl, Or.inr (hnr rfl)⟩
  · cases hc : changed (check p e st) e
    · simp only [↓reduceIte, Bool.false_eq_true, and_false, iff_false]
      exact ⟨hno rfl, Or.inr (hnr rfl)⟩
    · simp only [↓reduceIte, and_self, iff_true]
      obtain ⟨env, h⟩ := run_hist (p := p) (ph := ph) (e := e) (l := l) (check p e st)
      have : Ran e st (run p ph e l (check p e st)) := ⟨[(e, env)], h, _, List.mem_singleton_self _, rfl⟩
      exact ⟨this, Or.inl this⟩

theorem range_split {n e : Nat} (h : e < n) : ∃ A B, List.range n = A ++ e :: B ∧ (∀ x ∈ A, x ≠ e) ∧ ∀ x ∈ B, x ≠ e := by
  obtain ⟨A, B, h1⟩ := List.append_of_mem (List.mem_range.mpr h)
  have h2 : (A ++ e :: B).Nodup := h1 ▸ List.nodup_range
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at h2
  exact ⟨A, B, h1, fun x hx => h2.2.2 x hx e (Or.inl rfl), fun x hx hc => h2.2.1.1 (hc ▸ hx)⟩

theorem same_foldl {e : Nat} {f : St → Nat → St} {u : Bool} (hf : ∀ st j, j ≠ e → Same e st (f st j))
    (hx : ∀ st j, Exec p u st → Exec p u (f st j)) : ∀ (L : List Nat), (∀ x ∈ L, x ≠ e) → ∀ st, Exec p u st →
      Same e st (L.foldl f st) ∧ Exec p u (L.foldl f st)
  | [], _, st, h => ⟨.refl e st, h⟩
  | j :: L, hL, st, h => by
    have := same_foldl hf hx L (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ (hx st j h)
    exact ⟨(hf st j (hL j List.mem_cons_self)).trans this.1, this.2⟩

/-- The phase in which an effect is visited. -/
def phaseOf (l : Lab) : Phase := if l.role.isUser then .user else .traverse

/-- **A batch visits each effect once**: before the visit, only other effects run, and after it too. -/
theorem batch_visit {st : St} (h : Exec p false st) {e : Nat} {l : Lab} (hl : lab p e = some l) :
    ∃ s, Exec p l.role.isUser s ∧ Same e st s ∧ Same e (visit p (phaseOf l) e s) (batch p st) := by
  obtain ⟨A, B, hr, hA, hB⟩ := range_split (List.getElem?_eq_some_iff.mp hl).1
  have hu : isUser p e = l.role.isUser := by simp [isUser, hl]
  have t1 : ∀ st j, j ≠ e → Same e st (if isUser p j then st else visit p .traverse j st) := fun st j hj => by
    split
    · exact .refl e st
    · exact same_visit hj _ _
  have t2 : ∀ st j, Exec p false st → Exec p false (if isUser p j then st else visit p .traverse j st) := fun st j h => by
    split
    · exact h
    · rename_i hc; exact .traverse j (Bool.eq_false_iff.mpr hc) h
  have u1 : ∀ st j, j ≠ e → Same e st (if isUser p j then visit p .user j st else st) := fun st j hj => by
    split
    · exact same_visit hj _ _
    · exact .refl e st
  have u2 : ∀ st j, Exec p true st → Exec p true (if isUser p j then visit p .user j st else st) := fun st j h => by
    split
    · rename_i hc; exact .user j hc h
    · exact h
  have b1 : ∀ st, Same e st (between st) := fun st => ⟨rfl, rfl, id, fun _ => Nat.le_refl _, [], rfl, fun _ h => by cases h⟩
  have e1 : ∀ st, Same e st (endBatch st) := fun st =>
    ⟨rfl, rfl, fun h => by simp [endBatch, h], fun _ => Nat.le_refl _, [], rfl, fun _ h => by cases h⟩
  unfold batch
  rw [tabulate_eq]
  unfold traverse userPhase
  rw [show size p = (p.entries .client).length from rfl, hr]
  simp only [List.foldl_append, List.foldl_cons]
  obtain ⟨a1, a2⟩ := same_foldl t1 t2 A hA st h
  cases hU : l.role.isUser
  · rw [hU] at hu
    refine ⟨_, a2, a1, ?_⟩
    simp only [hu, Bool.false_eq_true, ↓reduceIte, phaseOf, hU]
    obtain ⟨c1, c2⟩ := same_foldl t1 t2 B hB _ (Exec.traverse e hu a2)
    obtain ⟨d1, d2⟩ := same_foldl u1 u2 A hA _ (Exec.between c2)
    obtain ⟨g1, _⟩ := same_foldl u1 u2 B hB _ d2
    exact (((c1.trans (b1 _)).trans d1).trans g1).trans (e1 _)
  · rw [hU] at hu
    simp only [hu, ↓reduceIte, phaseOf, hU]
    obtain ⟨c1, c2⟩ := same_foldl t1 t2 B hB _ a2
    obtain ⟨d1, d2⟩ := same_foldl u1 u2 A hA _ (Exec.between c2)
    refine ⟨_, d2, ((a1.trans c1).trans (b1 _)).trans d1, ?_⟩
    obtain ⟨g1, _⟩ := same_foldl u1 u2 B hB _ (Exec.user e hu d2)
    exact g1.trans (e1 _)

/-! ## The lists of callbacks without statements -/

/-- A list of callbacks that write nothing: they only read variables. -/
def Quiet (p : Prog) (l : Lab) : Prop :=
  (l.role = .before ∨ l.role = .after) ∧ ∀ cb ∈ cbsOf p .client l, cb.body = []

/-- What effect `e` has recorded is up to date, and has the versions of the end of its last run. -/
def Hold (p : Prog) (e : Nat) (st : St) : Prop :=
  ∃ v, st.snap e = some v ∧ (∀ s ∈ st.deps e, st.mem.wv s = v s) ∧ Fresh p st.mem (st.deps e)

/-- A list of callbacks without statements that is not marked holds. -/
def QInv (p : Prog) (a : Option Nat) (u : Bool) (st : St) : Prop :=
  ∀ e l, lab p e = some l → Quiet p l → some e ≠ a → st.mark e = true ∨ (u = true ∧ st.next e = true) ∨ Hold p e st

theorem signals_tgt {l l' : Lab} (hl' : l' ∈ rders p) {env env' : E} (h : tgt p l' ∈ signals p l env) :
    tgt p l' ∈ signals p l env' := by
  have ht : (∃ i, tgt p l' = .ver i) ∨ ∃ i x, tgt p l' = .prop i x := by
    rcases der_role (rders_der hl') with h | ⟨k, h⟩
    · exact Or.inl ⟨_, tgt_ver h⟩
    · exact Or.inr ⟨_, _, tgt_prop h⟩
  unfold signals at h ⊢
  rcases List.mem_append.mp h with h | h
  · exfalso
    simp only [List.mem_filter, List.mem_append, List.mem_map] at h
    rcases ht with ⟨_, ht⟩ | ⟨_, _, ht⟩ <;> rw [ht] at h <;> simp at h
  · refine List.mem_append_right _ ?_
    split
    · rename_i hi; rw [ite_eq_left hi] at h; exact h
    · rename_i hi
      rw [ite_eq_right hi] at h
      refine (List.mem_append.mp h).elim (fun h => List.mem_append_left _ ?_) (List.mem_append_right _)
      obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      refine List.mem_flatMap.mpr ⟨a, ha, List.mem_append_left _ ?_⟩
      rcases List.mem_append.mp h with h | h
      · rcases mem_sigT h with ⟨x, hx, h⟩ | ⟨_, _, h⟩
        · exact sigT_mem hx h
        · rcases ht with ⟨_, ht⟩ | ⟨_, _, ht⟩ <;> rw [ht] at h <;> cases h
      · obtain ⟨_, _, h⟩ := nestedProxy_signal h
        rcases ht with ⟨_, ht⟩ | ⟨_, _, ht⟩ <;> rw [ht] at h <;> cases h

theorem log_clos {m : Mem} (h : MInv p m) : ∀ {ls : List Lab} {need : List Src}, (∀ s ∈ need, s ≠ .log) →
    Src.log ∉ closR p m.der ls need
  | [], _, hn, hc => hn _ hc rfl
  | l :: ls, need, hn, hc => by
    unfold closR at hc
    split at hc
    · refine log_clos h (fun s hs => ?_) hc
      rintro rfl
      simp only [List.mem_append] at hs
      rcases hs with hs | hs | hs
      · rcases dneeds_signal hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · cases hd : m.der (tgt p l) with
        | none => rw [hd] at hs; cases hs
        | some r =>
          rw [hd] at hs
          obtain ⟨l', _, _, env, h1⟩ := h.recd _ _ hd
          rw [show ((some r).map (·.deps)).getD [] = r.deps from rfl, h1] at hs
          rcases dreads_split hs with hs | ⟨_, _, hs⟩
          · rcases dneeds_signal hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
          · cases hs
      · exact hn _ hs rfl
    · exact log_clos h hn hc

theorem not_log {s : Src} (h : s.isSignal = true) : s ≠ .log := by rintro rfl; cases h

/-- The steps of callbacks without statements keep what the effect has recorded up to date. -/
theorem quiet_steps (hw : p.Wf) {e : Nat} {ph : Phase} {i : Nat} {k : Kind} : ∀ {cbs : List CB} {n : Nat} {st : St},
    (∀ cb ∈ cbs, cb.body = []) → MInv p st.mem → (∀ s ∈ st.deps e, s.isSignal = true) → Fresh p st.mem (st.deps e) →
      let st' := (callSteps p i k n cbs).foldl (doStep p (some e) ph true) st
      Fresh p st'.mem (st'.deps e)
  | [], _, _, _, _, _, hf => hf
  | cb :: cbs, n, st, hq, hm, hs, hf => by
    simp only [callSteps, hq cb List.mem_cons_self, stmtSteps, List.map_nil, List.nil_append, List.foldl_cons]
    refine quiet_steps hw (fun c hc => hq c (List.mem_cons_of_mem _ hc)) ?_ ?_ ?_ <;>
      simp only [doStep, logW, List.foldl_cons, List.foldl_nil, ↓reduceIte] <;> unfold wr <;> split
    · exact ensure_minv hm
    · exact (ensure_minv hm).assign (by simp) (by simp)
    all_goals simp only [setAt, ↓reduceIte]
    · exact fun s h => (List.mem_append.mp h).elim (hs s) fun h => let ⟨_, _, h⟩ := List.mem_flatMap.mp h; sig_signal h
    · exact fun s h => (List.mem_append.mp h).elim (hs s) fun h => let ⟨_, _, h⟩ := List.mem_flatMap.mp h; sig_signal h
    · exact fresh_append (ensure_keep hw _ hm (fun s h => not_plain_prev (hs s h)) hf).2 (ensure_fresh hw _ hm)
    · refine fresh_assign (log_clos (ensure_minv hm) fun s h => not_log ?_)
        (fresh_append (ensure_keep hw _ hm (fun s h => not_plain_prev (hs s h)) hf).2 (ensure_fresh hw _ hm))
      exact (List.mem_append.mp h).elim (hs s) fun h => let ⟨_, _, h⟩ := List.mem_flatMap.mp h; sig_signal h

theorem hold_run (hw : p.Wf) {e : Nat} {l : Lab} (hq : Quiet p l) {ph : Phase} {st : St} (hm : MInv p st.mem) :
    Hold p e (run p ph e l st) := by
  have hobs : ∀ env, obs p l env = signals p l env := fun env => by unfold obs; rcases hq.1 with h | h <;> rw [h]
  have h1 : Fresh p (begin p e l st).mem ((begin p e l st).deps e) := by
    simp only [begin, setAt, ↓reduceIte, hobs]
    exact fresh_mono (fun l' hl' h => signals_tgt hl' h) (ensure_fresh hw _ hm)
  have h2 : ∀ s ∈ (begin p e l st).deps e, s.isSignal = true := by
    simp only [begin, setAt, ↓reduceIte, hobs]
    exact fun s hs => signals_signal hs
  have h3 : MInv p (begin p e l st).mem := ensure_minv hm
  refine ⟨_, by simp only [run, finish, setAt, ↓reduceIte], fun _ _ => rfl, ?_⟩
  show Fresh p ((steps p l).foldl (doStep p (some e) ph (Role.tracks l.role)) (begin p e l st)).mem
    (((steps p l).foldl (doStep p (some e) ph (Role.tracks l.role)) (begin p e l st)).deps e)
  have hb := hq.2
  unfold steps cbsOf at *
  rcases hq.1 with hr | hr <;> simp only [hr, Role.tracks] at hb ⊢ <;> exact quiet_steps hw hb h3 h2 h1

theorem hold_same (hw : p.Wf) {e : Nat} {st st' : St} (hm : MInv p st.mem) (hs : ∀ s ∈ st.deps e, s.isSignal = true)
    {need : List Src} (h1 : st'.mem = ensure p need st.mem) (h2 : st'.deps e = st.deps e) (h3 : st'.snap e = st.snap e)
    (h : Hold p e st) : Hold p e st' := by
  obtain ⟨v, g1, g2, g3⟩ := h
  have hk := ensure_keep hw need hm (fun s h => not_plain_prev (hs s h)) g3
  exact ⟨v, h3.trans g1, by rw [h1, h2]; exact fun s h => (hk.1 s h).trans (g2 s h), by rw [h1, h2]; exact hk.2⟩

theorem qinv_wr {a : Option Nat} {u : Bool} {st : St} (h : QInv p a u st) {ph : Phase} (hph : ph = .user → u = true)
    (w : Src × Cell) : QInv p a u (wr p a ph st w) := by
  unfold wr
  split
  · exact h
  · intro e l hl hq he
    dsimp only
    by_cases hc : w.1 ∈ clos p st.mem.der (st.deps e)
    · cases ph
      · exact Or.inl (by simp [hc, he.symm])
      · exact Or.inl (by simp [hc, he.symm])
      · exact Or.inr (Or.inl ⟨hph rfl, by simp [hc, he.symm]⟩)
    · rcases h e l hl hq he with h1 | ⟨h1, h2⟩ | ⟨v, h1, h2, h3⟩
      · exact Or.inl (by simp [h1])
      · exact Or.inr (Or.inl ⟨h1, by simp [h2]⟩)
      · refine Or.inr (Or.inr ⟨v, h1, fun s hs => ?_, fresh_assign hc h3⟩)
        rw [← h2 s hs]
        exact (write_ne st.mem (by rintro rfl; exact hc (closR_sub hs))).2

theorem qinv_doStep (hw : p.Wf) {a : Option Nat} {u : Bool} {st : St} (hi : Inv p a u st) (h : QInv p a u st)
    {ph : Phase} (hph : ph = .user → u = true) (tr : Bool) (s : Step) : QInv p a u (doStep p a ph tr st s) := by
  unfold doStep
  refine foldl_inv (QInv p a u) (fun st w h => qinv_wr h hph w) _ _ ?_
  intro e l hl hq he
  refine (h e l hl hq he).imp id (Or.imp id fun h => hold_same hw hi.g.mem (hi.g.sig e) (need := s.reads st.mem.env) rfl ?_ rfl h)
  cases a with
  | none => rfl
  | some a =>
    dsimp only
    split
    · have : e ≠ a := fun hc => he (by rw [hc])
      simp [setAt, this]
    · rfl

theorem qinv_doSteps (hw : p.Wf) {a : Option Nat} {u : Bool} {ph : Phase} (hph : ph = .user → u = true) (tr : Bool) :
    ∀ {ss : List Step} {st : St}, (∀ s ∈ ss, s.Ok) → Inv p a u st → QInv p a u st →
      QInv p a u (ss.foldl (doStep p a ph tr) st)
  | [], _, _, _, h => h
  | s :: _, _, hs, hi, h => by
    rw [List.foldl_cons]
    exact qinv_doSteps hw hph tr (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (inv_doStep hph (hs s List.mem_cons_self) tr hi) (qinv_doStep hw hi h hph tr s)

/-- `m` is the state before the check of the effect that runs, which brought `need` up to date. -/
theorem qinv_run (hw : p.Wf) {u : Bool} {ph : Phase} (hph : ph = .user → u = true) {st : St} (hi : Inv p none u st)
    (h : QInv p none u st) {e : Nat} {l : Lab} (hl : lab p e = some l) {need : List Src} (hn : ∀ s ∈ need, s.isSignal = true)
    (hv : ∀ i, Src.ver i ∈ need → mine p i e = true) {mk : Nat → Bool} (hmk : ∀ j, j ≠ e → mk j = st.mark j) :
    QInv p none u (run p ph e l { st with mem := ensure p need st.mem, mark := mk }) := by
  have hb := inv_begin hw hi hl hn hv hmk
  have hq : QInv p (some e) u (begin p e l { st with mem := ensure p need st.mem, mark := mk }) := by
    intro j l' hl' hq' hne
    have hne : j ≠ e := fun hc => hne (by rw [hc])
    have h1 := h j l' hl' hq' (by simp)
    simp only [begin, setAt, hne, ↓reduceIte, hmk j hne]
    refine h1.imp id (Or.imp id fun h1 => ?_)
    have h2 : Hold p j { st with mem := ensure p need st.mem, mark := mk } :=
      hold_same hw hi.g.mem (hi.g.sig j) rfl rfl rfl h1
    exact hold_same hw (st := { st with mem := ensure p need st.mem, mark := mk }) (ensure_minv hi.g.mem) (hi.g.sig j) rfl
      (by simp [setAt, hne]) rfl h2
  have h2 := qinv_doSteps hw hph (Role.tracks l.role) (ss := steps p l) (fun s hs => steps_ok hs) hb hq
  intro j l' hl' hq' _
  by_cases hje : j = e
  · subst hje
    rw [hl] at hl'; cases hl'
    exact Or.inr (Or.inr (hold_run hw hq' (ensure_minv hi.g.mem)))
  · refine (h2 j l' hl' hq' (by simpa using hje)).imp id (Or.imp id ?_)
    rintro ⟨v, h1, h3⟩
    exact ⟨v, by simpa [run, finish, setAt, hje] using h1, h3⟩

theorem qinv_visit (hw : p.Wf) {u : Bool} {ph : Phase} (hph : ph = .user → u = true) {st : St} (hi : Inv p none u st)
    (h : QInv p none u st) (e : Nat) : QInv p none u (visit p ph e st) := by
  unfold visit
  split
  · exact h
  · rename_i l hl
    split
    · split
      · exact qinv_run hw hph hi h hl (hi.g.sig e) (fun i hd => (hi.g.dver e i hd).1) (mk := setAt st.mark e false)
          fun j hj => by simp [setAt, hj]
      · rename_i hc
        intro j l' hl' hq' _
        by_cases hje : j = e
        · subst hje
          refine Or.inr (Or.inr ?_)
          unfold changed at hc
          split at hc
          · exact absurd rfl hc
          · rename_i v hv
            simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Decidable.not_not] at hc
            exact ⟨v, hv, hc, ensure_fresh hw _ hi.g.mem⟩
        · simp only [check, setAt, hje, ↓reduceIte]
          exact (h j l' hl' hq' (by simp)).imp id (Or.imp id (hold_same hw hi.g.mem (hi.g.sig j) rfl rfl rfl))
    · exact h

theorem Exec.quiet (hw : p.Wf) {u : Bool} {st : St} (h : Exec p u st) : QInv p none u st := by
  induction h with
  | mounted =>
    refine (foldl_inv (fun st => Inv p none false st ∧ QInv p none false st) (fun st e h => ?_) _ _
      ⟨inv_start, fun _ _ _ _ _ => Or.inl rfl⟩).2
    unfold create
    split
    · exact h
    · rename_i l hl
      split
      · exact h
      · rw [tabulate_eq, run_eq]
        exact ⟨inv_run hw (by simp) h.1 hl (by simp) (by simp) fun _ _ => rfl,
          qinv_run hw (by simp) h.1 h.2 hl (by simp) (by simp) fun _ _ => rfl⟩
  | event ev h ih =>
    unfold Pkg91AnnexBLegacy16.event
    rw [tabulate_eq]
    exact qinv_doSteps hw (by simp) false (fun s hs => stmtSteps_ok hs) (h.inv hw) ih
  | traverse e _ h ih => exact qinv_visit hw (by simp) (h.inv hw) ih e
  | between _ ih =>
    intro e l hl hq hn
    exact (ih e l hl hq hn).imp id (Or.imp (fun ⟨h, _⟩ => by cases h) id)
  | user e _ h ih => exact qinv_visit hw (fun _ => rfl) (h.inv hw) ih e
  | endBatch _ ih =>
    intro e l hl hq hn
    rcases ih e l hl hq hn with h | ⟨_, h⟩ | h
    · exact Or.inl (by simp [Pkg91AnnexBLegacy16.endBatch, h])
    · exact Or.inl (by simp [Pkg91AnnexBLegacy16.endBatch, h])
    · exact Or.inr (Or.inr h)

end SvelteLegacy.Pkg91AnnexBLegacy16
