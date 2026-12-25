/-
  Annex D.1, package 07-reactivity-01: the state in which a `flushSync()` called by an effect
  returns (req batch.flushsync.nested, req batch.inv.flush-completeness, req batch.flushsync.applies).

  `go_ok` (`MachineEffectProofs.lean`) says that every dirty effect waits to be visited, by the
  current batch or by a round of an enclosing flush. That is too weak for a nested flush: an
  implementation that left an effect of the nested batch to the enclosing round would satisfy it.
  Here the rounds of the enclosing flushes are taken out of the state (`vw K`), so that what a nested
  flush leaves dirty is known exactly: an effect that was dirty before the call, that no change made
  so far had scheduled in the batch, and that the traversal of the nested flush does not reach
  (`pullE`).

  `Calls` are the calls that the machine makes inside an operation; `calls_inv` shows that the
  hypotheses of the theorems hold at each of them, so at every nested `flushSync()`.

  Clause references: sec-flush, sec-flushbatch, sec-processbatch, sec-resolveroots,
  sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.MachineUnifyFuel

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity01

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-! ### The state without the enclosing rounds -/

/-- The state with other rounds in progress (sec-processbatch). -/
def sf (F : List (List Nat)) (st : MS V X R) : MS V X R := { st with frames := F }

/-- The state without the `K` outermost rounds in progress: with `K` the number of rounds in progress
  when a nested `flushSync()` is called (sec-flushbatch), only the rounds of the nested flush are
  left. -/
def vw (K : Nat) (st : MS V X R) : MS V X R := sf (st.frames.take (st.frames.length - K)) st

theorem schedule_sf (F : List (List Nat)) (st : MS V X R) (e : Nat) :
    schedule (sf F st) e = sf F (schedule st e) := by
  unfold schedule sf; dsimp only; split <;> rfl

theorem foldl_schedule_sf (F : List (List Nat)) (l : List Nat) : ∀ st : MS V X R,
    l.foldl schedule (sf F st) = sf F (l.foldl schedule st) := by
  induction l with
  | nil => intro st; rfl
  | cons a l ih => intro st; simp only [List.foldl_cons, schedule_sf, ih]

theorem markAll_sf (F : List (List Nat)) (st : MS V X R) (x : Sig) : markAll (sf F st) x = sf F (markAll st x) :=
  foldl_schedule_sf F _ st

theorem markRun_sf (F : List (List Nat)) (st : MS V X R) (x : Sig) : markRun (sf F st) x = sf F (markRun st x) :=
  foldl_schedule_sf F _ st

theorem ensureBatch_sf (F : List (List Nat)) (st : MS V X R) : ensureBatch (sf F st) = sf F (ensureBatch st) := by
  unfold ensureBatch sf; dsimp only; split <;> rfl

theorem addWrite_sf (F : List (List Nat)) (st : MS V X R) (i : Nat) : addWrite (sf F st) i = sf F (addWrite st i) := by
  unfold addWrite sf; dsimp only; split <;> rfl

theorem wr_sf (F : List (List Nat)) (b : Bool) (st : MS V X R) (i : Nat) (v : V) :
    wr g b (sf F st) i v = sf F (wr g b st i v) := by
  by_cases h1 : g.x.srcEquals i v (st.d.sval i) = true
  · have h1' : g.x.srcEquals i v ((sf F st).d.sval i) = true := h1
    unfold wr; rw [ite_eq_left h1, ite_eq_left h1']
  have h1' : ¬ g.x.srcEquals i v ((sf F st).d.sval i) = true := h1
  unfold wr; rw [ite_eq_right h1, ite_eq_right h1']
  by_cases h2 : g.server = true
  · rw [ite_eq_left h2, ite_eq_left h2]; rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  simp only [ensureBatch_sf]
  cases b with
  | true =>
    simp only [↓reduceIte]
    exact (congrArg (fun s => addWrite s i) (markRun_sf F { ensureBatch st with
      d := setS g.x i v (ensureBatch st).d, bws := (ensureBatch st).bws ++ [((ensureBatch st).bid, i, v)] } _)).trans
      (addWrite_sf F _ i)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact markAll_sf F { ensureBatch st with
      d := setS g.x i v (ensureBatch st).d, bws := (ensureBatch st).bws ++ [((ensureBatch st).bid, i, v)] } _

theorem wrList_sf (F : List (List Nat)) (ws : List (Nat × V)) : ∀ st : MS V X R,
    wrList g ws (sf F st) = sf F (wrList g ws st) := by
  induction ws with
  | nil => intro st; rfl
  | cons p ws ih =>
    intro st
    show wrList g ws (wr g false (sf F st) p.1 p.2) = sf F (wrList g ws (wr g false st p.1 p.2))
    rw [wr_sf, ih]

theorem abortE_sf (F : List (List Nat)) (why : Why) (e : Nat) (st : MS V X R) :
    abortE g why e (sf F st) = sf F (abortE g why e st) := by
  unfold abortE
  cases h : st.effs e with
  | none =>
    have h' : (sf F st).effs e = none := h
    simp only [h']
  | some r =>
    have h' : (sf F st).effs e = some r := h
    simp only [h']
    split
    · exact wrList_sf g F _ { st with effs := oset st.effs e { r with req := false }, ev := st.ev ++ [MEv.abort ⟨.eff e, r.runs - 1, why, g.x.stale⟩] }
    · rfl

theorem startRun_sf (F : List (List Nat)) (e : Nat) (st : MS V X R) :
    startRun g e (sf F st) = sf F (startRun g e st) := by
  unfold startRun
  rw [abortE_sf]
  cases h : (abortE g .rerun e st).effs e with
  | none =>
    have h' : (sf F (abortE g .rerun e st)).effs e = none := h
    simp only [h, h']
  | some r =>
    have h' : (sf F (abortE g .rerun e st)).effs e = some r := h
    simp only [h, h']; rfl

theorem commitRun_sf (F : List (List Nat)) (td : Option (List (Nat × V))) (st : MS V X R) :
    commitRun g td (sf F st) = sf F (commitRun g td st) := by
  unfold commitRun
  cases hstk : st.stk with
  | nil =>
    have h' : (sf F st).stk = [] := hstk
    simp only [h']
  | cons f fs =>
    have h' : (sf F st).stk = f :: fs := hstk
    simp only [h']
    cases he : st.effs f.e with
    | none =>
      have he' : (sf F st).effs f.e = none := he
      simp only [he']; rfl
    | some r =>
      have he' : (sf F st).effs f.e = some r := he
      simp only [he']
      split
      · split
        · rename_i ws
          exact wrList_sf g F ws { st with
            stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e),
            ev := st.ev ++ [MEv.stop f.e true f.rq] ++ [MEv.teardown f.e] }
        · rfl
      · split
        · rename_i h; symm; rw [ite_eq_left (by exact h)]; exact (schedule_sf F _ _).symm
        · rename_i h; symm; rw [ite_eq_right (by exact h)]; rfl

theorem create_sf (F : List (List Nat)) (t : Nat) (st : MS V X R) : create t (sf F st) = sf F (create t st) := rfl

theorem good_sf {st : MS V X R} (hs : Good g st) (F : List (List Nat)) : Good g (sf F st) :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- An elementary operation keeps the invariant also without the enclosing rounds. -/
theorem keep_vw {st st' : MS V X R} {E : List Nat} (K : Nat) (k : Keep g st st') (h : GI E (vw K st)) :
    GI E (vw K st') := by
  have k' : Keep g (vw K st) (vw K st') :=
    ⟨good_sf g k.good _, k.sched, by show List.take _ _ = List.take _ _; rw [k.frames], k.held, k.stk, k.exc,
      k.live, k.dirty, k.ev, k.effs, k.count, k.bid, k.next⟩
  exact k'.gi g h

theorem vw_exc {S : MS V X R} (E : List Nat) (K : Nat) (h : S.exc = true) : GI E (vw K S) :=
  gi_of_exc E (by exact h)

/-- **The invariant of no lost updates without the enclosing rounds** (req batch.flushsync.nested):
  every task of the machine keeps it. It is `go_ok` for the state without the `K` outermost
  rounds, which the task does not visit. -/
theorem go_vw (hg : g.x.Acyclic) (K n : Nat) : ∀ (t : Task V X) (st : MS V X R) (E : List Nat), Good g st →
    K ≤ st.frames.length → (t = .round → K < st.frames.length) → GI (preE t E) (vw K st) →
    GI E (vw K (go g n t st)) := by
  induction n with
  | zero => intro t st E _ _ _ _; exact vw_exc E K rfl
  | succ n ih =>
    -- the rest of a task after a call that leaves the rounds in progress as they were
    have seq : ∀ (t' : Task V X) (S : MS V X R) (E : List Nat), Good g S →
        (S.exc = false → K ≤ S.frames.length ∧ (t' = .round → K < S.frames.length) ∧ GI (preE t' E) (vw K S)) →
        GI E (vw K (go g n t' S)) := by
      intro t' S E hS h
      cases hx : S.exc with
      | true => exact vw_exc E K ((go_post g hg n t' hS).1.exc hx)
      | false => obtain ⟨h1, h2, h3⟩ := h hx; exact ih t' S E hS h1 h2 h3
    intro t st E hs hK hR hgi
    cases t with
    | runE e =>
      rw [go]
      split
      · rename_i hn
        exact gi_uncons hgi (fun _ hl => absurd hl (by simp [vw, sf, MS.live, hn]))
      · rename_i r hr
        split
        · rename_i hdd
          exact gi_uncons hgi (fun _ hl => absurd hl (by simp [vw, sf, MS.live, hr, hdd]))
        · have k0 := clearKids_keep g hs e
          have hK0 : K ≤ (clearKids e st).frames.length := by rw [k0.frames]; exact hK
          have g1 := ih (.destroyKids r.kids) (clearKids e st) (e :: E) k0.good hK0 (fun h => by cases h) (keep_vw g K k0 hgi)
          obtain ⟨p1, s1⟩ := go_post g hg n (.destroyKids r.kids) k0.good
          have k2 := teardownE_keep g p1.good e
          have g2 := keep_vw g K k2 g1
          dsimp only
          split
          · rename_i hc
            exact gi_uncons g2 (fun hx hl => by
              have hx' : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).exc = false := hx
              have hl' : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := hl
              simp [hx', hl'] at hc)
          · rename_i hc
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
            have hl2 : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by simpa using hc.2
            have p3 := (startRun_ok g hg k2.good hl2 (gi_all g k2.good (E := e :: List.range _) (fun e he => List.mem_cons_of_mem _ (List.mem_range.mpr he))))
            refine seq _ _ E p3.1.good (fun _ => ⟨?_, (fun h => by cases h), ?_⟩)
            · rw [p3.2.2.1, k2.frames, (s1 (excF g k2.post hc.1)).1, k0.frames]; exact hK
            · have := (startRun_ok g hg (st := vw K _) (good_sf g k2.good _) hl2 g2).2.1
              unfold vw at this
              rw [startRun_sf] at this
              unfold vw
              rw [p3.2.2.1]; exact this
    | exec p =>
      have op : ∀ (next : EP V X) (S : MS V X R), Keep g st S → GI E (vw K (go g n (.exec next) S)) :=
        fun next S k => ih (.exec next) S E k.good (by rw [k.frames]; exact hK) (fun h => by cases h) (keep_vw g K k hgi)
      cases p with
      | done td =>
        rw [go]
        have := (commitRun_ok g hg (st := vw K st) (good_sf g hs _) hgi td).2.1
        unfold vw at this
        rw [commitRun_sf] at this
        unfold vw
        rw [(commitRun_ok g hg hs (gi_all g hs (E := List.range _) (fun e he => List.mem_range.mpr he)) td).2.2.1]
        exact this
      | throw => rw [go]; exact vw_exc E K (abruptRun_ok g hg hs).2
      | read s k => rw [go]; exact op _ _ (readE_keep g hg hs (tracksTop g st) s)
      | readU s k => rw [go]; exact op _ _ (readE_keep g hg hs false s)
      | write i v next => rw [go]; exact op _ _ (wr_keep g hs (tracksTop g st) i v)
      | assign d v next => rw [go]; exact op _ _ (asgE_keep g hg hs d v)
      | signal next => rw [go]; exact op _ _ (setRq_keep g hs)
      | tracking k => rw [go]; exact op _ _ (Keep.refl g hs)
      | spawn t next =>
        rw [go]
        obtain ⟨p1, s1⟩ := go_post g hg n (.spawn t) hs
        have g1 := ih (.spawn t) st E hs hK (fun h => by cases h) hgi
        split
        · exact vw_exc E K (abruptRun_ok g hg p1.good).2
        · exact seq _ _ E p1.good (fun hx => ⟨by rw [(s1 hx).1]; exact hK, (fun h => by cases h), g1⟩)
      | flush next =>
        rw [go]
        obtain ⟨p1, s1⟩ := go_post g hg n .flush hs
        have g1 := ih .flush st E hs hK (fun h => by cases h) hgi
        split
        · exact vw_exc E K (abruptRun_ok g hg p1.good).2
        · exact seq _ _ E p1.good (fun hx => ⟨by rw [(s1 hx).1]; exact hK, (fun h => by cases h), g1⟩)
    | spawn t =>
      rw [go]
      split
      · exact hgi
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        have hall := gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he)
        obtain ⟨p1, _, hl1, _⟩ := create_ok g hs hsv hall t
        have g1 : GI (st.next :: E) (vw K (create t st)) :=
          (create_ok g (st := vw K st) (good_sf g hs _) hsv hgi t).2.1
        have hK1 : K ≤ (create t st).frames.length := hK
        dsimp only
        split
        · have k1 := ensureBatch_keep g p1.good
          have k2 := schedule_keep g k1.good st.next
          have k3 := attach_keep g hg k2.good (topEff st) st.next
          refine keep_vw g K k3 (gi_uncons (keep_vw g K k2 (keep_vw g K k1 g1)) (fun _ _ _ _ => .inl ?_))
          obtain ⟨l, e1, m1⟩ := schedule_eq (ensureBatch (create t st)) st.next
          show st.next ∈ (schedule (ensureBatch (create t st)) st.next).sched
          rw [e1]; exact m1
        · have hall1 := gi_all g p1.good (E := st.next :: List.range (create t st).next) (fun e he => List.mem_cons_of_mem _ (List.mem_range.mpr he))
          have p3 := startRun_ok g hg p1.good hl1 hall1
          have g3 : GI E (vw K (startRun g st.next (create t st))) := by
            have := (startRun_ok g hg (st := vw K (create t st)) (good_sf g p1.good _) hl1 g1).2.1
            unfold vw at this
            rw [startRun_sf] at this
            unfold vw
            rw [p3.2.2.1]; exact this
          have g4 := ih (.exec (g.prog t)) _ E p3.1.good (by rw [p3.2.2.1]; exact hK1) (fun h => by cases h) g3
          have p4 := (go_post g hg n (.exec (g.prog t)) p3.1.good).1
          split
          · rename_i hx4
            exact vw_exc E K ((go_post g hg n (.destroyE st.next) p4.good).1.exc hx4)
          · exact keep_vw g K (attach_keep g hg p4.good (topEff st) st.next) g4
    | destroyE e =>
      rw [go]
      split
      · exact hgi
      · rename_i r hr
        split
        · exact hgi
        · have k0 := clearKids_keep g hs e
          have g1 := ih (.destroyKids r.kids) (clearKids e st) E k0.good (by rw [k0.frames]; exact hK) (fun h => by cases h) (keep_vw g K k0 hgi)
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have k2 := teardownE_keep g p1.good e
          exact keep_vw g K (markDead_keep g hg k2.good e) (keep_vw g K k2 g1)
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact hgi
      | cons c cs =>
        rw [go]
        have k1 := abortE_keep g hs .destroy c
        have g1 := keep_vw g K k1 hgi
        have hK1 : K ≤ (abortE g .destroy c st).frames.length := by rw [k1.frames]; exact hK
        split
        · rename_i rc hrc
          split
          · have k2 := detach_keep g k1.good c
            exact ih (.destroyKids cs) _ E k2.good (by rw [k2.frames]; exact hK1) (fun h => by cases h) (keep_vw g K k2 g1)
          · have g2 := ih (.destroyE c) _ E k1.good hK1 (fun h => by cases h) g1
            obtain ⟨p2, s2⟩ := go_post g hg n (.destroyE c) k1.good
            exact seq _ _ E p2.good (fun hx => ⟨by rw [(s2 hx).1]; exact hK1, (fun h => by cases h), g2⟩)
        · exact ih (.destroyKids cs) _ E k1.good hK1 (fun h => by cases h) g1
    | flush =>
      rw [go]
      split
      · exact hgi
      split
      · exact hgi
      split
      · exact hgi
      split
      · exact vw_exc E K rfl
      · rename_i hlim
        have hall := gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he)
        have p1 := (flushStep_ok g hs (by omega) hall).1
        have g1 : GI E (vw K ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R)) := by
          intro hx e he hl hr hd
          have hlen : (st.frames.length + 1 - K) = (st.frames.length - K) + 1 := by omega
          have hfr : (vw K ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R)).frames =
              (st.sched ++ pullE g st) :: st.frames.take (st.frames.length - K) := by
            show List.take (((st.sched ++ pullE g st) :: st.frames).length - K) _ = _
            rw [List.length_cons, hlen, List.take_succ_cons]
          rcases hgi hx e he hl hr hd with h | h | h
          · exact .inr (.inl ⟨st.sched ++ pullE g st, by rw [hfr]; simp, List.mem_append_left _ h⟩)
          · obtain ⟨f, hf, hef⟩ := h; exact .inr (.inl ⟨f, by rw [hfr]; exact List.mem_cons_of_mem _ hf, hef⟩)
          · exact .inr (.inr h)
        have hK1 : K < ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R).frames.length := by
          show K < ((st.sched ++ pullE g st) :: st.frames).length
          rw [List.length_cons]; omega
        have g2 := ih .round _ E p1.good (Nat.le_of_lt hK1) (fun _ => hK1) g1
        obtain ⟨p2, s2⟩ := go_post g hg n .round p1.good
        exact seq _ _ E p2.good (fun hx => ⟨by rw [(s2 hx).1]; exact hK, (fun h => by cases h), g2⟩)
    | round =>
      have hlt := hR rfl
      rw [go]
      split
      · exact hgi
      split
      · rename_i hf; rw [hf] at hlt; cases hlt
      · rename_i fs hf
        rw [hf, List.length_cons] at hlt
        have e1 : (vw K ({ st with frames := fs } : MS V X R)) = sf (fs.take (fs.length - K)) st := rfl
        have e2 : vw K st = sf ([] :: fs.take (fs.length - K)) st := by
          unfold vw; rw [hf, List.length_cons, show fs.length + 1 - K = (fs.length - K) + 1 by omega, List.take_succ_cons]
        rw [e2] at hgi; rw [e1]
        exact (roundPopNil_ok g (st := sf ([] :: fs.take (fs.length - K)) st) (good_sf g hs _) hgi rfl).2
      · rename_i e es fs hf
        rw [hf, List.length_cons] at hlt
        have hK1 : K < ({ st with frames := es :: fs } : MS V X R).frames.length := by show K < (es :: fs).length; rw [List.length_cons]; exact hlt
        have e1 : (vw K ({ st with frames := es :: fs } : MS V X R)) = sf (es :: fs.take (fs.length - K)) st := by
          show sf (List.take ((es :: fs).length - K) (es :: fs)) st = _
          rw [List.length_cons, show fs.length + 1 - K = (fs.length - K) + 1 by omega, List.take_succ_cons]
        have e2 : vw K st = sf ((e :: es) :: fs.take (fs.length - K)) st := by
          unfold vw; rw [hf, List.length_cons, show fs.length + 1 - K = (fs.length - K) + 1 by omega, List.take_succ_cons]
        have g1 : GI (e :: E) (vw K ({ st with frames := es :: fs } : MS V X R)) := by
          rw [e1]
          have h' : GI E (sf ((e :: es) :: fs.take (fs.length - K)) st) := by rw [← e2]; exact hgi
          exact (roundPop_ok g (st := sf ((e :: es) :: fs.take (fs.length - K)) st) (good_sf g hs _) h' rfl).2
        have hs1 : Good g ({ st with frames := es :: fs } : MS V X R) := good_sf g hs _
        dsimp only
        split
        · rename_i hl
          obtain ⟨k2, hd2⟩ := isDirtyE_ok g hg hs1 e
          have g2 := keep_vw g K k2 g1
          have hK2 : K < (isDirtyE g e ({ st with frames := es :: fs } : MS V X R)).2.frames.length := by rw [k2.frames]; exact hK1
          split
          · have g3 := ih (.runE e) _ E k2.good (Nat.le_of_lt hK2) (fun h => by cases h) g2
            obtain ⟨p3, s3⟩ := go_post g hg n (.runE e) k2.good
            have hK3 := fun hx => (congrArg List.length (s3 hx).1).symm ▸ hK2
            exact seq _ _ E p3.good (fun hx => ⟨Nat.le_of_lt (hK3 hx), fun _ => hK3 hx, g3⟩)
          · rename_i hb
            simp only [Bool.not_eq_true] at hb
            exact ih .round _ E k2.good (Nat.le_of_lt hK2) (fun _ => hK2)
              (gi_uncons g2 (fun _ hl' hr' hd' => .inl (hd2 hb hl' hr' hd')))
        · rename_i hl
          simp only [Bool.not_eq_true] at hl
          exact ih .round _ E hs1 (Nat.le_of_lt hK1) (fun _ => hK1)
            (gi_uncons g1 (fun _ hl' => by rw [show (vw K ({ st with frames := es :: fs } : MS V X R)).live e = false from hl] at hl'; cases hl'))

/-! ### What a nested flush leaves -/

/-- An effect is up to date (req reactivity.inv.no-lost-updates): its status is clean, a run of it has
  recorded its dependencies, and every signal that its last run read outside `untrack` is up to date and
  has the version that the run saw (sec-isdirty). -/
def UpToDate (S : MS V X R) (e : Nat) : Prop :=
  ∃ r, S.effs e = some r ∧ r.forced = false ∧ r.ran = true ∧ CleanDeps S.d r.deps

theorem upToDate_of {S : MS V X R} {e : Nat} (hl : S.live e = true) (hd : S.dirtyB e = false) : UpToDate S e := by
  obtain ⟨r, hr, _⟩ := live_some hl
  exact ⟨r, hr, (dirtyB_false_iff hr).1 hd⟩

theorem pullE_nil {st : MS V X R} (h : st.sched = []) : pullE g st = [] := by
  have : (st.frames.flatten.filter
      (fun e => st.live e && !st.running e && !st.sched.contains e && visitB g st e)) = [] :=
    List.filter_eq_nil_iff.mpr (fun e _ => by unfold visitB; simp [h])
  unfold pullE
  rw [this]; rfl

/-- The state in which a round starts (steps 5.a to 5.c of sec-processbatch): the scheduled effects and
  those that the traversal reaches besides them wait in the new round. -/
def roundStart (st : MS V X R) : MS V X R :=
  { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }

/-- FlushBatch with something scheduled, within the round limit, is a round and the rest of the flush
  (sec-flushbatch, step 5 of sec-processbatch). -/
theorem flush_step (n : Nat) {st : MS V X R} (hsv : g.server = false) (hx : st.exc = false) (h0 : st.sched ≠ [])
    (hl : ¬ g.limit < st.count) :
    go g (n + 1) .flush st = go g n .flush (go g n .round (roundStart g st)) := by
  rw [go, ite_eq_right (by simp [hsv]), ite_eq_right (by simp [hx]), ite_eq_right h0, ite_eq_right hl]; rfl

/-- **A nested `flushSync()` applies the changes made so far** (req batch.flushsync.nested,
  req batch.flushsync.applies, req batch.inv.flush-completeness). Let `st` be any well-formed state, with
  any runs and any rounds of enclosing flushes in progress (`calls_inv`: every state in which an effect
  calls `flushSync()` is one), and let the call return normally. Then nothing is scheduled, the runs
  and the rounds in progress are those of the call, and every live effect that is not running and
  was not held by a batch dropped earlier is up to date with the current values, those written by
  the running effect and by the effects that the nested flush ran included. The only exception is an
  effect `e` that was already dirty at the call, that no write since the last flush had scheduled
  (`st.sched` holds the effects of the batch that the call flushes), and that the traversal of the
  nested flush does not visit (`pullE`): it was made dirty by the batch whose commit is in
  progress. -/
theorem nested_flush_applies (hg : g.x.Acyclic) (hsv : g.server = false) (n : Nat) {st : MS V X R} (hs : Good g st)
    (hx : (go g n .flush st).exc = false) :
    (go g n .flush st).sched = [] ∧ (go g n .flush st).bopen = false ∧ (go g n .flush st).frames = st.frames ∧
    (go g n .flush st).stk.map Fr.e = st.stk.map Fr.e ∧
    ∀ e, (go g n .flush st).live e = true → (go g n .flush st).running e = false → e ∉ st.held →
      UpToDate (go g n .flush st) e ∨
      (st.live e = true ∧ st.dirtyB e = true ∧ e ∉ st.sched ∧ e ∉ pullE g st) := by
  obtain ⟨hsc, hbo⟩ := flush_done g n st hsv hx
  obtain ⟨hp, hsh⟩ := go_post g hg n .flush hs
  obtain ⟨hfr, hstk⟩ := hsh hx
  refine ⟨hsc, hbo, hfr, hstk, fun e hl hr hnh => ?_⟩
  cases hd : (go g n .flush st).dirtyB e with
  | false => exact .inl (upToDate_of hl hd)
  | true =>
    refine .inr ?_
    have hlive : st.live e = true → e < st.next := fun h => by
      obtain ⟨r, hr, _⟩ := live_some h; exact hs.2.1 e (by simp [hr])
    cases n with
    | zero => rw [go] at hx; cases hx
    | succ n =>
      by_cases hxs : st.exc = true
      · rw [hp.exc hxs] at hx; cases hx
      by_cases h0 : st.sched = []
      · have e0 : go g (n + 1) .flush st = { st with bopen := false } := by
          rw [go, ite_eq_right (by simp [hsv]), ite_eq_right hxs, ite_eq_left h0]
        rw [e0] at hl hd
        exact ⟨hl, hd, by rw [h0]; simp, by rw [pullE_nil g h0]; simp⟩
      by_cases hlim : g.limit < st.count
      · rw [go, ite_eq_right (by simp [hsv]), ite_eq_right hxs, ite_eq_right h0, ite_eq_left hlim] at hx; cases hx
      rw [flush_step g n hsv (by simpa using hxs) h0 hlim] at hx hl hd hr hsc hp hfr
      let F := (List.range st.next).filter
        (fun e => st.live e && st.dirtyB e && !decide (e ∈ st.sched ++ pullE g st))
      let S1 : MS V X R := roundStart g st
      have hall := gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he)
      have p1 : Post g st S1 := (flushStep_ok g hs (by omega) hall).1
      have hv1 : vw st.frames.length S1 = sf [st.sched ++ pullE g st] S1 := by
        show sf (List.take ((_ :: st.frames).length - _) _) S1 = _
        rw [List.length_cons, show st.frames.length + 1 - st.frames.length = 1 by omega]; rfl
      have g1 : GI F (vw st.frames.length S1) := by
        rw [hv1]
        intro _ x hx' hl' _ hd'
        refine .inr (.inl ⟨_, List.mem_singleton_self _, Classical.byContradiction (fun hn => hx' ?_)⟩)
        refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, ?_⟩
        · obtain ⟨r, hr, _⟩ := live_some hl'; exact hs.2.1 x (by rw [show st.effs x = some r from hr]; rfl)
        · have a : st.live x = true := hl'
          have b : st.dirtyB x = true := hd'
          simp [a, b, hn]
      have hK1 : st.frames.length < S1.frames.length := by show _ < (_ :: st.frames).length; simp
      have g2 := go_vw g hg st.frames.length n .round S1 F p1.good (Nat.le_of_lt hK1) (fun _ => hK1) g1
      obtain ⟨p2, s2⟩ := go_post g hg n .round p1.good
      have hx2 := excF g (go_post g hg n .flush p2.good).1 hx
      have g3 := go_vw g hg st.frames.length n .flush _ F p2.good
        (by rw [(s2 hx2).1]; exact Nat.le_refl _) (fun h => by cases h) g2
      have hv3 : (vw st.frames.length (go g n .flush (go g n .round S1))).frames = [] := by
        show List.take _ _ = _
        rw [show (go g n .flush (go g n .round S1)).frames = st.frames from hfr]; simp
      by_cases hF : e ∈ F
      · obtain ⟨_, hf⟩ := List.mem_filter.mp hF
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append, not_or] at hf
        exact ⟨hf.1.1, hf.1.2, hf.2.1, hf.2.2⟩
      · exfalso
        rcases g3 hx e hF hl hr hd with h | ⟨f, hf, _⟩ | h
        · rw [show (vw st.frames.length (go g n .flush (go g n .round S1))).sched = [] from hsc] at h; cases h
        · rw [hv3] at hf; cases hf
        · exact hnh (hp.held e h)

/-- **The exception of the requirement** (req batch.flushsync.nested, req batch.flushsync.applies): the
  dirty effects that a nested `flushSync()` leaves wait in a round of an enclosing flush, so they run
  later in that commit. The hypothesis `GI [] st` is the invariant of the machine, which holds at every
  call (`calls_inv`). -/
theorem nested_flush_left (hg : g.x.Acyclic) (hsv : g.server = false) (n : Nat) {st : MS V X R} (hs : Good g st)
    (hgi : GI [] st) (hx : (go g n .flush st).exc = false) {e : Nat} (hl : (go g n .flush st).live e = true)
    (hr : (go g n .flush st).running e = false) (hh : e ∉ st.held) (hn : ¬ UpToDate (go g n .flush st) e) :
    ∃ f ∈ (go g n .flush st).frames, e ∈ f := by
  obtain ⟨h1, _, h3, _, _⟩ := nested_flush_applies g hg hsv n hs hx
  obtain ⟨p, g1, _⟩ := go_ok g hg n .flush st [] hs hgi
  cases hd : (go g n .flush st).dirtyB e with
  | false => exact absurd (upToDate_of hl hd) hn
  | true =>
    rcases g1 hx e (by simp) hl hr hd with h | h | h
    · rw [h1] at h; cases h
    · exact h
    · exact absurd (p.held e h) hh

/-! ### Every nested call -/

/-- The calls that a task of the machine makes, one level (`go`). -/
inductive Call : Nat × Task V X × MS V X R → Nat × Task V X × MS V X R → Prop
  | runKids {n e st r} : st.effs e = some r → r.dead = false →
      Call (n + 1, .runE e, st) (n, .destroyKids r.kids, clearKids e st)
  | runFn {n e st r} : st.effs e = some r → r.dead = false →
      (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true →
      (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).exc = false →
      Call (n + 1, .runE e, st) (n, .exec (g.prog r.t), startRun g e (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))))
  | read {n s k st} : Call (n + 1, .exec (.read s k), st)
      (n, .exec (k (readE g (tracksTop g st) s st).2), (readE g (tracksTop g st) s st).1)
  | readU {n s k st} : Call (n + 1, .exec (.readU s k), st) (n, .exec (k (readE g false s st).2), (readE g false s st).1)
  | write {n i v next st} : Call (n + 1, .exec (.write i v next), st) (n, .exec next, wr g (tracksTop g st) st i v)
  | assign {n d v next st} : Call (n + 1, .exec (.assign d v next), st) (n, .exec next, asgE g d v st)
  | signal {n next st} : Call (n + 1, .exec (.signal next), st) (n, .exec next, setRq st)
  | tracking {n k st} : Call (n + 1, .exec (.tracking k), st) (n, .exec (k (tracksTop g st)), st)
  | spawn {n t next st} : Call (n + 1, .exec (.spawn t next), st) (n, .spawn t, st)
  | spawnNext {n t next st} : (go g n (.spawn t) st).exc = false →
      Call (n + 1, .exec (.spawn t next), st) (n, .exec next, go g n (.spawn t) st)
  /-- The call of `flushSync()` by the running effect. -/
  | flush {n next st} : Call (n + 1, .exec (.flush next), st) (n, .flush, st)
  | flushNext {n next st} : (go g n .flush st).exc = false →
      Call (n + 1, .exec (.flush next), st) (n, .exec next, go g n .flush st)
  | create {n t st} : g.server = false → g.kind t ≠ .user →
      Call (n + 1, .spawn t, st) (n, .exec (g.prog t), startRun g st.next (create t st))
  | flushRound {n st} : g.server = false → st.exc = false → st.sched ≠ [] → st.count ≤ g.limit →
      Call (n + 1, .flush, st) (n, .round, { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] })
  | flushRest {n st} : g.server = false → st.exc = false → st.sched ≠ [] → st.count ≤ g.limit →
      Call (n + 1, .flush, st) (n, .flush, go g n .round { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] })
  | roundRun {n e es fs st} : st.exc = false → st.frames = (e :: es) :: fs →
      Call (n + 1, .round, st) (n, .runE e, (isDirtyE g e { st with frames := es :: fs }).2)
  | roundRest {n e es fs st} : st.exc = false → st.frames = (e :: es) :: fs → ({ st with frames := es :: fs } : MS V X R).live e = true →
      (isDirtyE g e { st with frames := es :: fs }).1 = true →
      Call (n + 1, .round, st) (n, .round, go g n (.runE e) (isDirtyE g e { st with frames := es :: fs }).2)
  | roundClean {n e es fs st} : st.exc = false → st.frames = (e :: es) :: fs → ({ st with frames := es :: fs } : MS V X R).live e = true →
      (isDirtyE g e { st with frames := es :: fs }).1 = false →
      Call (n + 1, .round, st) (n, .round, (isDirtyE g e { st with frames := es :: fs }).2)
  | roundDead {n e es fs st} : st.exc = false → st.frames = (e :: es) :: fs → ({ st with frames := es :: fs } : MS V X R).live e = false →
      Call (n + 1, .round, st) (n, .round, { st with frames := es :: fs })

/-- The calls that a task makes, at any depth. Not included: the calls made by DestroyEffect and
  DestroyEffectChildren, which run no effect, so no `flushSync()` is called in them. -/
inductive Calls : Nat × Task V X × MS V X R → Nat × Task V X × MS V X R → Prop
  | refl (a) : Calls a a
  | step {a b c} : Calls a b → Call g b c → Calls a c

/-- The tasks that destroy effects: they call no function of an effect. -/
def isDestroy : Task V X → Bool
  | .destroyE _ => true
  | .destroyKids _ => true
  | _ => false

theorem call_inv (hg : g.x.Acyclic) {a b : Nat × Task V X × MS V X R} (h : Call g a b)
    (ha : Good g a.2.2 ∧ GI (preE a.2.1 []) a.2.2) :
    Good g b.2.2 ∧ (isDestroy b.2.1 = false → GI (preE b.2.1 []) b.2.2) := by
  have keep : ∀ {st S : MS V X R}, Good g st ∧ GI [] st → Keep g st S → Good g S ∧ (∀ _ : isDestroy (.flush : Task V X) = false, GI [] S) :=
    fun h k => ⟨k.good, fun _ => k.gi g h.2⟩
  have post : ∀ {st : MS V X R} (n : Nat) (t : Task V X), Good g st → GI (preE t []) st →
      Good g (go g n t st) ∧ GI [] (go g n t st) :=
    fun n t h1 h2 => ⟨(go_ok g hg n t _ [] h1 h2).1.good, (go_ok g hg n t _ [] h1 h2).2.1⟩
  cases h with
  | runKids he hd => exact ⟨(clearKids_keep g ha.1 _).good, fun h => by cases h⟩
  | @runFn n e st r he hd hl hx =>
    have k0 := clearKids_keep g ha.1 e
    obtain ⟨p1, g1, _⟩ := go_ok g hg n (.destroyKids r.kids) _ [e] k0.good (k0.gi g ha.2)
    have k2 := teardownE_keep g p1.good e
    have := startRun_ok g hg k2.good hl (k2.gi g g1)
    exact ⟨this.1.good, fun _ => this.2.1⟩
  | read => exact keep ha (readE_keep g hg ha.1 _ _)
  | readU => exact keep ha (readE_keep g hg ha.1 _ _)
  | write => exact keep ha (wr_keep g ha.1 _ _ _)
  | assign => exact keep ha (asgE_keep g hg ha.1 _ _)
  | signal => exact keep ha (setRq_keep g ha.1)
  | tracking => exact ⟨ha.1, fun _ => ha.2⟩
  | spawn => exact ⟨ha.1, fun _ => ha.2⟩
  | @spawnNext n t _ _ _ => exact ⟨(post n (.spawn t) ha.1 ha.2).1, fun _ => (post n (.spawn t) ha.1 ha.2).2⟩
  | flush => exact ⟨ha.1, fun _ => ha.2⟩
  | @flushNext n _ _ _ => exact ⟨(post n .flush ha.1 ha.2).1, fun _ => (post n .flush ha.1 ha.2).2⟩
  | @create n t st hsv _ =>
    obtain ⟨p1, g1, hl1, _⟩ := create_ok g ha.1 hsv ha.2 t
    have := startRun_ok g hg p1.good hl1 g1
    exact ⟨this.1.good, fun _ => this.2.1⟩
  | flushRound _ _ _ hl =>
    have := flushStep_ok g ha.1 hl ha.2
    exact ⟨this.1.good, fun _ => this.2⟩
  | @flushRest n st _ _ _ hl =>
    have := flushStep_ok g ha.1 hl ha.2
    have := post n .round this.1.good this.2
    exact ⟨this.1, fun _ => this.2⟩
  | @roundRun n e es fs st _ hf =>
    obtain ⟨p1, g1⟩ := roundPop_ok g ha.1 ha.2 hf
    have k := (isDirtyE_ok g hg p1.good e).1
    exact ⟨k.good, fun _ => k.gi g g1⟩
  | @roundRest n e es fs st _ hf _ _ =>
    obtain ⟨p1, g1⟩ := roundPop_ok g ha.1 ha.2 hf
    have k := (isDirtyE_ok g hg p1.good e).1
    have := post n (.runE e) k.good (k.gi g g1)
    exact ⟨this.1, fun _ => this.2⟩
  | @roundClean n e es fs st _ hf _ hb =>
    obtain ⟨p1, g1⟩ := roundPop_ok g ha.1 ha.2 hf
    obtain ⟨k, hd⟩ := isDirtyE_ok g hg p1.good e
    exact ⟨k.good, fun _ => gi_uncons (k.gi g g1) (fun _ hl' hr' hd' => .inl (hd hb hl' hr' hd'))⟩
  | @roundDead n e es fs st _ hf hl =>
    obtain ⟨p1, g1⟩ := roundPop_ok g ha.1 ha.2 hf
    exact ⟨p1.good, fun _ => gi_uncons g1 (fun _ hl' => by rw [hl] at hl'; cases hl')⟩

/-- **The hypotheses hold at every call** (req batch.flushsync.nested): in every state in which a task of
  the machine, started by an operation from outside any reaction in a reachable state, calls another
  task that runs effects, the state is well-formed and every live dirty effect that is not running
  waits to be visited. -/
theorem calls_inv (hg : g.x.Acyclic) {st0 : MS V X R} (h0 : TopInv g st0) {n0 : Nat} {t0 : Task V X}
    (ht : t0 = .flush ∨ ∃ t, t0 = .spawn t) {b : Nat × Task V X × MS V X R} (h : Calls g (n0, t0, st0) b) :
    Good g b.2.2 ∧ (isDestroy b.2.1 = false → GI (preE b.2.1 []) b.2.2) := by
  have hd : ∀ {a b : Nat × Task V X × MS V X R}, Call g a b → isDestroy a.2.1 = false := by
    intro a b h; cases h <;> rfl
  induction h with
  | refl =>
    refine ⟨h0.1, fun _ => ?_⟩
    rcases ht with h | ⟨t, h⟩ <;> subst h <;> exact h0.2.2.2.2.1
  | step _ hc ih => exact call_inv g hg hc ⟨ih.1, ih.2 (hd hc)⟩

/-- **`flushSync()` called by an effect** (req batch.flushsync.nested), for every call that a flush or the
  creation of an effect root makes, at any depth: if the call returns normally, the running effect
  continues in a state in which nothing is scheduled and every live effect that is not running and
  was not dropped earlier is up to date, or waits in a round of the enclosing flush that had it
  before the call, no change made since having scheduled it. -/
theorem nested_flush (hg : g.x.Acyclic) (hsv : g.server = false) {st0 : MS V X R} (h0 : TopInv g st0) {n0 : Nat}
    {t0 : Task V X} (ht : t0 = .flush ∨ ∃ t, t0 = .spawn t) {n : Nat} {next : EP V X} {st : MS V X R}
    (h : Calls g (n0, t0, st0) (n + 1, .exec (.flush next), st)) (hx : (go g n .flush st).exc = false) :
    go g (n + 1) (.exec (.flush next)) st = go g n (.exec next) (go g n .flush st) ∧
    (go g n .flush st).sched = [] ∧ (go g n .flush st).stk.map Fr.e = st.stk.map Fr.e ∧
    ∀ e, (go g n .flush st).live e = true → (go g n .flush st).running e = false → e ∉ st.held →
      UpToDate (go g n .flush st) e ∨
      (st.dirtyB e = true ∧ e ∉ st.sched ∧ e ∉ pullE g st ∧ ∃ f ∈ (go g n .flush st).frames, e ∈ f) := by
  obtain ⟨hs, hgi⟩ := calls_inv g hg h0 ht h
  obtain ⟨h1, _, h3, h4, h5⟩ := nested_flush_applies g hg hsv n hs hx
  refine ⟨by rw [go]; simp [hx], h1, h4, fun e hl hr hh => ?_⟩
  by_cases hu : UpToDate (go g n .flush st) e
  · exact .inl hu
  · rcases h5 e hl hr hh with h | ⟨_, h7, h8, h9⟩
    · exact absurd h hu
    · exact .inr ⟨h7, h8, h9, nested_flush_left g hg hsv n hs (hgi rfl) hx hl hr hh hu⟩

end SvelteReactivity.Pkg07Reactivity01
