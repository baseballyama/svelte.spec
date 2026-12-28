/-
  Annex D.5 (SvelteStatic), work package 00-front-17: more operations of the runtime and their warnings
  (conformance.runtime.no-other-warnings).

  * `inert_each`: each `derived_inert` of any read has its own state, in which the condition of derived.inert holds.
  * `debugOcc`, `tag_exact`: the warnings of every run of a debug tag, one for each argument with a value that cannot be copied, also
    when an argument throws (debug.log.uncloneable, state.snapshot.warning).
  * `inspect_keeps`: InspectSnapshot emits no warning, whatever it copies (sec-evaluateinspect).
-/
import SvelteStatic.Pkg00Front17WarnState
import SvelteReactivity.Pkg10TemplateTags14Log
import SvelteReactivity.Pkg06Props08Unsafe
import SvelteSSR.Pkg16SpecialElements07Reqs

namespace SvelteStatic.Pkg00Front17WarnState

open SvelteStatic.Pkg00Front09

/-! ## Each `derived_inert` has its own state -/

section derived
open SvelteReactivity SvelteReactivity.Pkg05DerivedEffects03

variable {V X : Type}

/-- The condition of derived.inert in the state `s`, when the derived `d` is about to be evaluated again: it has a value, a dependency has
    changed (IsDirty, from a state before, found it dirty and ended in `s`), its owner is destroyed or paused, and it is not a connected derived for which
    the warning was already emitted since the last write. -/
structure Due (c : Cfg V X) (d : Nat) (s : St V X) : Prop where
  frozen : Frozen s d
  fresh : ¬ (s.muted d = true ∧ c.conn s d = true)
  stale : ∃ n stk chk s0, isDirty (updD c n stk chk) d s0 = (s, .dirty)

/-- The part of the log after `a` has a warning for `d` only where `Q` holds of a state with the log before the warning. -/
def Ea (Q : St V X → Prop) (d : Nat) (a b : St V X) : Prop :=
  (∃ L, b.log = a.log ++ L) ∧
    ∀ L1 L2, b.log = L1 ++ .warn d :: L2 → a.log.length ≤ L1.length → ∃ s, s.log = L1 ∧ Q s

variable {Q : St V X → Prop}

theorem Ea.trans {d : Nat} {a b e : St V X} (h1 : Ea Q d a b) (h2 : Ea Q d b e) : Ea Q d a e := by
  obtain ⟨⟨M1, e1⟩, w1⟩ := h1
  obtain ⟨⟨M2, e2⟩, w2⟩ := h2
  refine ⟨⟨M1 ++ M2, by rw [e2, e1, List.append_assoc]⟩, fun L1 L2 h hl => ?_⟩
  by_cases hb : b.log.length ≤ L1.length
  · exact w2 L1 L2 h hb
  · have hp : L1 ++ [.warn d] <+: b.log :=
      List.prefix_of_prefix_length_le ⟨L2, by rw [h]; simp⟩ ⟨M2, e2.symm⟩ (by simp; omega)
    obtain ⟨L3, h3⟩ := hp
    exact w1 L1 L3 (by rw [← h3]; simp) hl

theorem Ea.same {d : Nat} {a b : St V X} (L : List (Ev V X)) (hl : b.log = a.log ++ L) (hw : Ev.warn d ∉ L) : Ea Q d a b := by
  refine ⟨⟨L, hl⟩, fun L1 L2 h hn => absurd ?_ hw⟩
  rw [hl] at h
  have h' := congrArg (List.drop a.log.length) h
  rw [List.drop_left, List.drop_append_of_le_length hn] at h'
  rw [h']; simp

theorem Ea.refl (d : Nat) (st : St V X) : Ea Q d st st := .same [] (by simp) (by simp)

theorem Ea.emit (d : Nat) (st : St V X) {ev : Ev V X} (h : ev ≠ .warn d) : Ea Q d st (st.emit ev) :=
  .same [ev] rfl (by simpa using Ne.symm h)

theorem Ea.warn {d : Nat} {a b : St V X} (ha : Q a) (hl : b.log = a.log ++ [.warn d]) : Ea Q d a b := by
  refine ⟨⟨_, hl⟩, fun L1 L2 h hn => ⟨a, ?_, ha⟩⟩
  have h1 := congrArg List.length h
  rw [hl] at h h1
  simp only [List.length_append, List.length_cons, List.length_nil] at h1
  exact (List.append_inj h (by omega)).1

theorem ea_run (c : Cfg V X) (d : Nat) {rd : Reader V X} (hr : ∀ s st, Ea Q d st (rd s st).1) (trk : Bool)
    (ae : Option Nat) : ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X),
    Ea Q d st (runP c rd trk ae p acc own st).st := by
  intro p
  induction p with
  | ret v => intro _ _ st; exact .refl _ st
  | throw x => intro _ _ st; exact .refl _ st
  | read s k ih => intro acc own st; exact ((hr s st).trans (.emit _ _ (by simp))).trans (ih _ _ own _)
  | readU s k ih => intro acc own st; exact ((hr s st).trans (.emit _ _ (by simp))).trans (ih _ acc own _)
  | create fn k _ ih => intro acc own st; exact (Ea.same [.create st.nd ae] rfl (by simp)).trans (ih _ acc _ _)
  | say v next ih => intro acc own st; exact (Ea.emit d st (by simp)).trans (ih acc own _)

theorem ea_handle (d : Nat) (ae : Option Nat) (x : X) (st : St V X) : Ea Q d st (handleErr ae x st).1 := by
  unfold handleErr
  cases ae with
  | none => exact .refl _ st
  | some e =>
    dsimp only
    split
    · exact .refl _ st
    · split
      · exact .refl _ st
      · split
        · exact .same [_] rfl (by simp)
        · exact .refl _ st

theorem ea_get (c : Cfg V X) (d : Nat) {upd : Nat → St V X → St V X × Option X}
    (h : ∀ m st, Ea Q d st (upd m st).1) (s : Sig) (st : St V X) : Ea Q d st (getM c upd s st).1 := by
  cases s with
  | src i => exact .refl _ st
  | der m =>
    have := h m st
    simp only [getM]
    split
    · split <;> next e => rw [e] at this; exact this
    · exact .refl _ st

theorem ea_check (d : Nat) {upd : Nat → St V X → St V X × Option X} (h : ∀ m st, Ea Q d st (upd m st).1) :
    ∀ (deps : List Dp) (st : St V X), Ea Q d st (checkDeps upd deps st).1 := by
  intro deps
  induction deps with
  | nil => intro st; exact .refl _ st
  | cons p rest ih =>
    intro st
    unfold Pkg05DerivedEffects03.checkDeps
    split
    · split
      · exact ih st
      · exact .refl _ st
    · next e _ =>
      have := h e st
      split
      · next heq => rw [heq] at this; exact this
      · next heq =>
        rw [heq] at this
        split
        · exact this.trans (ih _)
        · exact this

theorem ea_commit (c : Cfg V X) (d m : Nat) (acc : Acc) (v : Except X V) (st : St V X) : Ea Q d st (commit c m acc v st) :=
  .same [] (by rw [(commit_rest c m acc v st).2.2.2.2.1, List.append_nil]) (by simp)

theorem ea_finish (c : Cfg V X) (d m : Nat) (o : Option Nat) (r : Res V X) : Ea Q d r.st (finishD c m o r).1 := by
  unfold finishD
  split
  · exact ea_commit _ _ _ _ _ _
  · next x _ =>
    have h := ea_handle (Q := Q) d o x r.st
    split <;> next e => rw [e] at h; exact h.trans (ea_commit _ _ _ _ _ _)

/-- ExecuteDerived: the warning is emitted in the state in which it starts. -/
theorem ea_exec (c : Cfg V X) (d : Nat) {rec : Rec V X} (h : ∀ stk chk m st, Ea Q d st (rec stk chk m st).1)
    (stk chk : List Nat) (m : Nat) (st : St V X)
    (hq : m = d → Frozen st d → ¬ (st.muted d = true ∧ c.conn st d = true) → Q st) : Ea Q d st (exec c rec stk chk m st).1 := by
  unfold exec
  dsimp only
  split
  · next hf =>
    simp only [Bool.and_eq_true] at hf
    unfold warnS
    split
    · exact .emit _ _ (by simp)
    · next hm =>
      simp only [Bool.and_eq_true] at hm
      by_cases he : m = d
      · subst he; exact .warn (hq rfl hf hm) rfl
      · exact .same [.warn m] rfl (by simpa using fun h => he h.symm)
  · split
    · exact .emit _ _ (by simp)
    · exact ((((Ea.emit d st (by simp)).trans (ea_run c d (ea_get c d (h (m :: stk) chk)) true _ _ [] [] _)).trans
        (ea_finish c d m _ _)).trans (.emit _ _ (by simp))).trans (.emit _ _ (by simp))

theorem ea_upd (c : Cfg V X) (d : Nat) (hQ : ∀ s, Due c d s → Q s) : ∀ (n : Nat) (stk chk : List Nat) (m : Nat) (st : St V X),
    Ea Q d st (updD c n stk chk m st).1 := by
  intro n
  induction n with
  | zero => intro stk chk m st; exact .emit _ st (by simp)
  | succ n ih =>
    intro stk chk m st
    show Ea Q d st (updStep c (updD c n) stk chk m st).1
    unfold Pkg05DerivedEffects03.updStep
    split
    · exact .emit _ st (by simp)
    · have hq : Ea Q d st (isDirty (updD c n stk (m :: chk)) m st).1 := by
        unfold isDirty
        split
        · exact .refl _ st
        · exact ea_check d (ih stk (m :: chk)) _ st
      split
      · next e => rw [e] at hq; exact hq.trans (.emit _ _ (by simp))
      · next e => rw [e] at hq; exact hq.trans (.emit _ _ (by simp))
      · next st' e =>
        rw [e] at hq
        exact hq.trans (ea_exec c d ih stk chk m st' fun hm hf hn => hQ _ ⟨hf, hn, n, stk, m :: chk, st, by rw [← hm]; exact e⟩)

/-- **Each `derived_inert` has its own occurrence** (derived.inert, derived.inert.paused, conformance.runtime.no-other-warnings): for
    every warning for `d` in the events of any read of a derived `m`, or of a check of it by a flush, from every state, whatever the
    functions of the program do, there is a state with exactly the events before this warning in which the condition holds (`Due`). Two
    warnings have different events before them, so there are never more warnings than states in which the condition holds; this
    includes a derived that another derived reads, and a derived whose owner is destroyed during the read. `aborted`: the signal of the last run of
    `m` was aborted, so its [[Status]] is dirty without a check. -/
theorem inert_each (c : Cfg V X) (n : Nat) (stk chk : List Nat) (aborted read : Bool) (m : Nat) {d : Nat} {st : St V X}
    {L1 L2 : List (Ev V X)} (h : touch c n stk chk aborted read m st = L1 ++ .warn d :: L2) :
    ∃ s, s.log = st.log ++ L1 ∧ (Due c d s ∨ aborted = true ∧ m = d ∧ s = st ∧ Frozen st d ∧ ¬ (st.muted d = true ∧ c.conn st d = true)) := by
  have hu : ∀ st', (aborted = true → st' = st) → Ea (fun s => Due c d s ∨ aborted = true ∧ m = d ∧ s = st ∧ Frozen st d ∧ ¬ (st.muted d = true ∧ c.conn st d = true))
      d st' (updA c n stk chk aborted m st').1 := by
    intro st' hst
    cases aborted
    · exact ea_upd c d (fun s h => .inl h) (n + 1) stk chk m st'
    · obtain rfl := hst rfl
      exact ea_exec c d (ea_upd c d (fun s h => .inl h) n) stk chk m st' fun hm hf hn => .inr ⟨rfl, hm, rfl, hf, hn⟩
  have ha : Ea (fun s => Due c d s ∨ aborted = true ∧ m = d ∧ s = st ∧ Frozen st d ∧ ¬ (st.muted d = true ∧ c.conn st d = true))
      d st (after c n stk chk aborted read m st) := by
    have h0 := hu st fun _ => rfl
    unfold after
    cases read
    · exact h0
    · dsimp only [getM]
      rw [ite_eq_left rfl]
      split
      · split <;> next e => rw [e] at h0; exact h0
      · exact .refl _ st
  obtain ⟨⟨L, e⟩, w⟩ := ha
  rw [touch_after, e, List.drop_left] at h
  exact w (st.log ++ L1) L2 (by rw [e, h, List.append_assoc]) (by simp)
end derived

/-! ## The debug tag -/

section debug
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State11 SvelteReactivity.Pkg10TemplateTags14
open SvelteReactivity.Pkg04State06 (Ev)

variable {P : Type} [DecidableEq P]

/-- `$state.snapshot` of the value `v` of an argument, in the memory `h` with the values `σ`, met a value that cannot be copied: `Taken` describes the
    copy, and `W.st.unc` are the values that it could not clone (`copy_lost`). -/
def CopyOcc (C : Pkg04State11.Ctx P) (md : Pkg10TemplateTags14.Mode) (eq : Nat → SV P → SV P → Bool) (v : XJ P) (h : H P) (σ : Nat → SV P) : Prop :=
  ∃ w B s' W c s1, Run eq (copyOf C md v) ⟨h, σ⟩ w B s' ∧ Taken C eq C.E.dev v ⟨enter md h, σ⟩ w B s1 W c ∧ s'.h = leave md h s1.h ∧ W.st.unc ≠ []

/-- The values are inside `v`, or `v` itself, and structured cloning of them failed (sec-snapshot-clone). -/
theorem copy_lost {C : Pkg04State11.Ctx P} {md : Pkg10TemplateTags14.Mode} {eq : Nat → SV P → SV P → Bool} {v : XJ P} {h : H P} {σ : Nat → SV P}
    (o : CopyOcc C md eq v h σ) : ∃ W x, Under C eq W v x ∧ Lost C eq W x := by
  obtain ⟨_, _, _, W, _, _, _, T, _, hu⟩ := o
  obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil hu
  exact ⟨W, x, T.unc x (by rw [e]; exact .head _)⟩

theorem snapshot_err {C : Pkg04State11.Ctx P} (hM : Mute C.E) (warn : Bool) (v : XJ P) {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P}
    {h h1 : H P} {x : Err} {B : List (Prg.Act (SV P))} (e : (Pkg04State11.snapshot C warn v h).exec eq σ = (.err x h1, B, σ1)) :
    h1.warns = h.warns := by
  have hc := Prg.All.exec eq σ _ (Prm.clone (prm_mute hM) mute_attempt C.fuel v none ⟨[], [], []⟩ h)
  unfold Pkg04State11.snapshot at e
  unfold M.bind at e
  rw [Prg.exec_bind] at e
  generalize (Pkg04State11.clone C C.fuel v none ⟨[], [], []⟩ h).exec eq σ = r at hc e
  obtain ⟨r, B1, σ'⟩ := r
  cases r with
  | ok a h' => cases e
  | err y h' => cases e; exact hc

/-- The warnings of one copy, whether it completes or throws. -/
theorem copy_exact {C : Pkg04State11.Ctx P} (hM : Mute C.E) (md : Pkg10TemplateTags14.Mode) (eq : Nat → SV P → SV P → Bool) (v : XJ P) (h : H P) (σ : Nat → SV P) :
    ((copyOf C md v h).exec eq σ).1.mem.warns =
      h.warns ++ (occ (CopyOcc C md eq v h σ) "state_snapshot_uncloneable").filter (warnsIn C.E.dev) := by
  have d1 : DevOnly "state_snapshot_uncloneable" := ⟨by decide +kernel, by decide +kernel⟩
  generalize hr : (copyOf C md v h).exec eq σ = r
  obtain ⟨r, B, σ'⟩ := r
  cases r with
  | err x h1 =>
    have hn : ¬ CopyOcc C md eq v h σ := by
      rintro ⟨w, B', s', _, _, _, h2, _⟩
      unfold Pkg04State11.Run at h2; rw [hr] at h2; cases h2
    rw [occ_false hn]
    simp only [List.filter_nil, List.append_nil]
    show h1.warns = h.warns
    cases md with
    | runes => exact snapshot_err hM _ v hr
    | legacy =>
      have h0 : (untrack (snapshotCall C [] v) h).exec eq σ = (.err x h1, B, σ') := hr
      unfold untrack at h0
      rw [Prg.exec_bind] at h0
      generalize hq : (snapshotCall C [] v { h with untrack := true }).exec eq σ = q at h0
      obtain ⟨res, B1, σ1⟩ := q
      cases res with
      | ok a h2 => cases h0
      | err y h2 =>
        have := snapshot_err hM _ v hq
        cases h0; exact this
  | ok w h1 =>
    have hr' : Run eq (copyOf C md v) ⟨h, σ⟩ w B ⟨h1, σ'⟩ := hr
    have key : ∀ {W c s1}, Taken C eq C.E.dev v ⟨enter md h, σ⟩ w B s1 W c → h1 = leave md h s1.h →
        h1.warns = h.warns ++ (if C.E.dev = true ∧ W.st.unc ≠ [] then ["state_snapshot_uncloneable"] else []) := by
      intro W c s1 T e
      have h5 := warned hM T
      have h6 : h1.warns = s1.h.warns := by rw [e]; cases md <;> rfl
      have h7 : (enter md h).warns = h.warns := by cases md <;> rfl
      rw [h6, h5]; show (enter md h).warns ++ _ = _; rw [h7]; rfl
    obtain ⟨W, c, s1, T, _, _, h4⟩ := copy_taken hr'
    have hk := key T h4
    show h1.warns = _
    refine (hk.trans ?_)
    congr 1
    refine of_dev d1 (fun ⟨hd, w', B', s', W', c', s1', h2, T', h4', hu⟩ => ?_) (fun hn => ?_)
    · have e : (Res.ok w h1, B, σ') = (Res.ok w' s'.h, B', s'.σ) := hr.symm.trans h2
      simp only [Prod.mk.injEq, Res.ok.injEq] at e
      obtain ⟨⟨rfl, e1⟩, rfl, _⟩ := e
      have hk' := key T' (e1.trans h4')
      rw [ite_eq_left (show C.E.dev = true ∧ W'.st.unc ≠ [] from ⟨hd, hu⟩)] at hk'
      exact List.append_cancel_left (hk.symm.trans hk')
    · refine ite_eq_right fun ⟨hd, hu⟩ => hn ⟨hd, w, B, _, W, c, s1, hr', T, h4, hu⟩

/-- The occurrences in one run of a debug tag: one for each argument that is evaluated and whose value cannot be copied, up to the first
    argument that throws (debug.log.uncloneable). -/
noncomputable def debugOcc (C : Pkg04State11.Ctx P) (md : Pkg10TemplateTags14.Mode) (eq : Nat → SV P → SV P → Bool) : List (Arg P) → H P → (Nat → SV P) → List String
  | [], _, _ => []
  | a :: as, h, σ => match (a.read h).exec eq σ with
    | (.err _ _, _, _) => []
    | (.ok v h1, _, σ1) => occ (CopyOcc C md eq v h1 σ1) "state_snapshot_uncloneable" ++
      match (copyOf C md v h1).exec eq σ1 with
      | (.err _ _, _, _) => []
      | (.ok _ h2, _, σ2) => debugOcc C md eq as h2 σ2

theorem collect_exact {C : Pkg04State11.Ctx P} (hM : Mute C.E) (md : Pkg10TemplateTags14.Mode) (eq : Nat → SV P → SV P → Bool) :
    ∀ (as : List (Arg P)) (ps : List (PKey × XJ P)) (h : H P) (σ : Nat → SV P), (∀ a ∈ as, Ev MuteAt a.read) →
      ((collect C md as ps h).exec eq σ).1.mem.warns = h.warns ++ (debugOcc C md eq as h σ).filter (warnsIn C.E.dev)
  | [], ps, h, σ, _ => by simp [collect, debugOcc, M.pure, Prg.exec, Res.mem]
  | a :: as, ps, h, σ, ha => by
    have e1 := Prg.All.exec eq σ _ (ha a (.head _) h)
    unfold collect debugOcc M.bind
    rw [Prg.exec_bind]
    generalize (a.read h).exec eq σ = r at e1 ⊢
    obtain ⟨r, B, σ1⟩ := r
    cases r with
    | err x h1 =>
      have e1 : h1.warns = h.warns := e1
      simpa [Prg.exec, Res.mem] using e1
    | ok v h1 =>
      have e2 := copy_exact hM md eq v h1 σ1
      dsimp only
      rw [Prg.exec_bind]
      generalize (copyOf C md v h1).exec eq σ1 = q at e2 ⊢
      obtain ⟨q, B2, σ2⟩ := q
      have e1 : h1.warns = h.warns := e1
      cases q with
      | err x h2 =>
        have e2 : h2.warns = _ := e2
        simp only [Prg.exec, Res.mem, List.append_nil]
        rw [e2, e1]
      | ok w h2 =>
        have e2 : h2.warns = _ := e2
        have e3 := collect_exact hM md eq as (put ps (.str a.name) w) h2 σ2 fun b hb => ha b (.tail _ hb)
        dsimp only
        rw [e3, e2, e1, List.filter_append, List.append_assoc]

/-- **Every run of a debug tag** (debug.log.uncloneable): its first run, one after a change, one that throws, in both modes. -/
theorem tag_exact {C : Pkg04State11.Ctx P} (hM : Mute C.E) (md : Pkg10TemplateTags14.Mode) (i : Nat) (t : Tag P) (s : S P) (ha : ∀ a ∈ t.args, Ev MuteAt a.read) :
    (runTag C md i t s).2.h.warns.drop s.h.warns.length =
      (debugOcc C md (eqOf C.E.O md) t.args (StateExt.startRun .effect s.h) s.σ).filter (warnsIn C.E.dev) := by
  have h := collect_exact hM md (eqOf C.E.O md) t.args [] (StateExt.startRun .effect s.h) s.σ ha
  have : (runTag C md i t s).2.h.warns = s.h.warns ++
      (debugOcc C md (eqOf C.E.O md) t.args (StateExt.startRun .effect s.h) s.σ).filter (warnsIn C.E.dev) := by
    unfold runTag
    dsimp only
    generalize (collect C md t.args [] (StateExt.startRun .effect s.h)).exec (eqOf C.E.O md) s.σ = r at h ⊢
    obtain ⟨r, B, σ'⟩ := r
    cases r <;> exact h
  rw [this, List.drop_left]
end debug

/-! ## `$inspect` -/

section inspect
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.Pkg06Props08

variable {P : Type} [DecidableEq P] {E : StateExt.Env P} {it : List (HObj P) → XJ P → List Nat}

theorem inspect_reads : ∀ l, KeepW (Pkg06Props08.readAll l : M P Unit)
  | [] => .pure _
  | s :: l => .bind (.getS s) (fun _ => inspect_reads l)

theorem inspect_idx (hE : EnvKeepW E) (rc : XJ P → Pkg06Props08.CS P → M P (CV P × Pkg06Props08.CS P)) (hrc : ∀ x st, KeepW (rc x st)) (v : XJ P) :
    ∀ ns st, KeepW (cloneIdxC E rc v ns st)
  | [], _ => .pure _
  | n :: ns, st => by
    unfold cloneIdxC
    refine .bind (kw_vHas hE v _) (fun b => ?_)
    split
    · exact .bind (KeepW.vGet hE v _) (fun x => .bind (hrc x st) (fun r => .bind (inspect_idx hE rc hrc v ns r.2) (fun _ => .pure _)))
    · exact inspect_idx hE rc hrc v ns st

theorem inspect_props (hE : EnvKeepW E) (rc : XJ P → Pkg06Props08.CS P → M P (CV P × Pkg06Props08.CS P)) (hrc : ∀ x st, KeepW (rc x st)) (v : XJ P) :
    ∀ ks st, KeepW (cloneKeysC E rc v ks st)
  | [], _ => .pure _
  | k :: ks, st => .bind (KeepW.vGet hE v k) (fun x => .bind (hrc x st) (fun r => .bind (inspect_props hE rc hrc v ks r.2) (fun _ => .pure _)))

theorem inspect_clone (hE : EnvKeepW E) : ∀ (n : Nat) (v : XJ P) (st : Pkg06Props08.CS P), KeepW (cloneC E it n v st)
  | 0, _, _ => .throw _
  | n + 1, v, st => by
    intro h
    have ih := inspect_clone hE n
    have p : ∀ x : CV P × Pkg06Props08.CS P, (M.pure x h : Prg (SV P) (Res P (CV P × Pkg06Props08.CS P))).All (fun r => r.mem.warns = h.warns) :=
      fun x => KeepW.pure x h
    have a := fun l => (KeepW.bind (inspect_idx hE _ ih v (List.range (lenJ E l)) ((v, .node st.2.length) :: st.1, st.2 ++ [.ord true [] (lenJ E l)]))
      (fun q => KeepW.pure ((CV.node st.2.length : CV P), (q.2.1, lset q.2.2 st.2.length (.ord true q.1 (lenJ E l))))))
    have b := fun ks => (KeepW.bind (inspect_props hE _ ih v ks ((v, .node st.2.length) :: st.1, st.2 ++ [.ord false [] 0]))
      (fun q => KeepW.pure ((CV.node st.2.length : CV P), (q.2.1, lset q.2.2 st.2.length (.ord false q.1 0)))))
    unfold cloneC
    split
    · exact p _
    · exact p _
    · split
      · exact p _
      · dsimp only
        split
        · exact KeepW.bind (inspect_reads _) (fun _ => KeepW.pure _) h
        · exact KeepW.bind (inspect_reads _) (fun _ => KeepW.pure _) h
        · exact KeepW.bind (KeepW.vGet hE v _) a h
        · exact KeepW.bind (kw_vKeys hE v) b h
        · exact KeepW.bind (inspect_reads _) (fun _ => KeepW.pure _) h
        · exact p _
        · exact p _

theorem inspect_list (hE : EnvKeepW E) (n : Nat) : ∀ vs st, KeepW (cloneL E it n vs st)
  | [], _ => .pure _
  | v :: vs, st => .bind (inspect_clone hE n v st) (fun r => .bind (inspect_list hE n vs r.2) (fun _ => .pure _))

/-- **InspectSnapshot emits no warning** (sec-evaluateinspect), whatever the inspected values are: also for functions and for objects that cannot be cloned,
    for which `$state.snapshot` warns. -/
theorem inspect_keeps (C : Pkg06Props08.Ctx P) (hE : EnvKeepW C.E) (vals : List (XJ P)) : KeepW (snapC C vals) :=
  .bind (inspect_list hE C.fuel vals ([], [])) (fun _ _ => rfl)
end inspect

end SvelteStatic.Pkg00Front17WarnState
