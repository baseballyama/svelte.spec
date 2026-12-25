/-
  Annex D.1, package 07-reactivity-01: when a flush throws (req tick.applies-pending, req tick.idle,
  req batch.flushsync.idle, req batch.flushsync.callback, req batch.settled).

  The theorems of `Pkg07Reactivity01Reqs.lean` say what holds when a flush returns, and what when it
  throws. Here it is proved that it throws only for a reason: if no function of an effect throws, and
  the synchronous creation of effects is well-founded (`SpawnWF`), then with enough fuel a flush throws
  only if its rounds exceeded the round limit (`flushNow_returns`). So in every other case `flushSync()`
  returns and the promises of `tick()` and `settled()` resolve to undefined (`tick_resolves`,
  `settled_resolves_undefined`), and lack of fuel is not the cause of an exception.

  `go_halts` (`MachineUnifyFuel.lean`) gives an amount of fuel beyond which the result does not change,
  but does not say that this result is not the exception of a machine that ran out of fuel. The
  induction is that of `go_halts`, with that statement added (`Cs`).

  Clause references: sec-flushbatch, sec-processbatch, sec-flush, sec-tick, sec-settled.
-/
import SvelteReactivity.Pkg07Reactivity01Batching
import SvelteReactivity.MachineUnifyFuel

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity01

open SvelteReactivity SvelteReactivity.XM

section machine
variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- No path of a function of an effect throws. (A read of a derived whose function throws gives the
  error to the program, `EP.read`, which may go on.) -/
def NoThrow : EP V X → Prop
  | .done _ => True
  | .throw => False
  | .read _ k => ∀ r, NoThrow (k r)
  | .readU _ k => ∀ r, NoThrow (k r)
  | .write _ _ next => NoThrow next
  | .assign _ _ next => NoThrow next
  | .spawn _ next => NoThrow next
  | .flush next => NoThrow next
  | .signal next => NoThrow next
  | .tracking k => ∀ b, NoThrow (k b)

/-- The cause of an exception in `b` that did not propagate in `a`: the round limit was exceeded
  (step 5.a of sec-processbatch). -/
def Cs (a b : MS V X R) : Prop := a.count ≤ b.count ∧ (b.exc = true → a.exc = true ∨ g.limit < b.count)

theorem Cs.refl (a : MS V X R) : Cs g a a := ⟨Nat.le_refl _, .inl⟩

variable {g} in
theorem Cs.trans {a b c : MS V X R} (h1 : Cs g a b) (h2 : Cs g b c) : Cs g a c := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun h => ?_⟩
  rcases h2.2 h with h | h
  · rcases h1.2 h with h | h
    · exact .inl h
    · exact .inr (Nat.lt_of_lt_of_le h h2.1)
  · exact .inr h

variable {g} in
theorem Cs.keep {a b : MS V X R} (k : Keep g a b) : Cs g a b :=
  ⟨Nat.le_of_eq k.count.symm, fun h => .inl (by rw [← k.exc]; exact h)⟩

/-- A step that changes neither the counter nor the exception. -/
theorem Cs.same {a b : MS V X R} (h1 : b.count = a.count) (h2 : b.exc = a.exc) : Cs g a b :=
  ⟨Nat.le_of_eq h1.symm, fun h => .inl (by rw [← h2]; exact h)⟩

/-- Task `t` returns from state `st`: from some amount of fuel on the machine gives the same result,
  which has an exception only if one propagated before or the round limit was exceeded. -/
def Ends (t : Task V X) (st : MS V X R) : Prop :=
  ∃ n res, (∀ m, n ≤ m → go g m t st = res) ∧ Cs g st res

theorem ends_of_eq {t : Task V X} {st : MS V X R} (N : Nat) (res : MS V X R) (hc : Cs g st res)
    (h : ∀ m, N ≤ m → go g (m + 1) t st = res) : Ends g t st :=
  ⟨N + 1, res, fun m hm => by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact h k (by omega), hc⟩

/-- The end of a run that an exception ended (sec-updatereaction, step 8). -/
theorem abruptRun_cs {a b : MS V X R} (h : Cs g a b) (hx : b.exc = true) : Cs g a (abruptRun b) := by
  have e : (abruptRun b).count = b.count := by
    unfold abruptRun; split
    · rfl
    · dsimp only; split
      · rfl
      · split <;> rfl
  exact ⟨by rw [e]; exact h.1, fun _ => by rw [e]; exact h.2 hx⟩

theorem commitRun_cs {st : MS V X R} (hs : Good g st) (td : Option (List (Nat × V))) : Cs g st (commitRun g td st) := by
  refine .same g (commitRun_same g td hs).2.1 ?_
  unfold commitRun
  split
  · rfl
  · rename_i f fs _
    dsimp only
    split
    · rfl
    · split
      · split
        · rename_i ws
          exact (wrList_keep g ws (st := { st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e), ev := st.ev ++ [MEv.stop f.e true f.rq] ++ [MEv.teardown f.e] }) ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩).exc
        · rfl
      · split
        · unfold schedule; split <;> rfl
        · rfl

theorem startRun_cs {st : MS V X R} (hs : Good g st) (e : Nat) : Cs g st (startRun g e st) := by
  have k := abortE_keep g hs .rerun e
  unfold startRun; dsimp only; split
  · exact .same g k.count k.exc
  · exact .keep k

variable (hg : g.x.Acyclic)
include hg

/-! ### DestroyEffect ends -/

/-- DestroyEffect and DestroyEffectChildren (sec-destroyeffect, sec-destroyeffectchildren) end:
  DestroyEffect empties the [[Children]] of the effect before it destroys them (step 1 of
  sec-destroyeffectchildren), so each level of the recursion has one effect with children less. -/
theorem destroy_ends (k : Nat) : ∀ (st : MS V X R), Good g st → nKids st ≤ k →
    (∀ e, Ends g (.destroyE e) st) ∧ (∀ cs, Ends g (.destroyKids cs) st) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
  have hE : ∀ (st : MS V X R), Good g st → nKids st ≤ k → ∀ e, Ends g (.destroyE e) st := by
    intro st hs hk e
    cases hr : st.effs e with
    | none => exact ends_of_eq g 0 st (.refl g _) (fun m _ => by rw [go]; simp only [hr])
    | some r =>
      by_cases hd : r.dead = true
      · exact ends_of_eq g 0 st (.refl g _) (fun m _ => by rw [go]; simp only [hr, hd, ↓reduceIte])
      · have hlt : e < st.next := hs.2.1 e (by simp [hr])
        cases hkids : r.kids with
        | nil =>
          have k0' := clearKids_keep g hs e
          refine ends_of_eq g 1 (markDead e (teardownE g e (clearKids e st))) (.keep ((k0').trans g ((teardownE_keep g k0'.good e).trans g (markDead_keep g hg (teardownE_keep g k0'.good e).good e)))) (fun m hm => ?_)
          obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
          rw [go]; simp only [hr, hd, hkids, Bool.false_eq_true, ↓reduceIte]; rw [go]
        | cons c cs =>
          have hk1 : hasKids st e = true := by simp [hasKids, hr, hkids]
          have hlt' := clearKids_lt hlt hk1
          have k0 := clearKids_keep g hs e
          obtain ⟨n1, s1, h1, f1⟩ := (ih (nKids (clearKids e st)) (by omega) (clearKids e st) k0.good
            (Nat.le_refl _)).2 (c :: cs)
          have p1 := (go_post g hg n1 (.destroyKids (c :: cs)) k0.good).1
          rw [h1 n1 (Nat.le_refl _)] at p1
          refine ends_of_eq g n1 (markDead e (teardownE g e s1)) (((Cs.keep k0).trans f1).trans (.keep ((teardownE_keep g p1.good e).trans g (markDead_keep g hg (teardownE_keep g p1.good e).good e)))) (fun m hm => ?_)
          rw [go]; simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]; rw [hkids, h1 m hm]
  refine fun st hs hk => ⟨hE st hs hk, fun cs => ?_⟩
  induction cs generalizing st with
  | nil => exact ends_of_eq g 0 st (.refl g _) (fun m _ => by rw [go])
  | cons c cs ihc =>
    have k1 := abortE_keep g hs .destroy c
    have q1 := abortE_ksub g .destroy c st
    have hk1 : nKids (abortE g .destroy c st) ≤ k := Nat.le_trans q1.le hk
    cases hc : (abortE g .destroy c st).effs c with
    | none =>
      obtain ⟨n3, s3, h3, f3⟩ := ihc _ k1.good hk1
      refine ends_of_eq g n3 s3 ((Cs.keep k1).trans f3) (fun m hm => ?_)
      rw [go]; simp only [hc]; exact h3 m hm
    | some rc =>
      by_cases hroot : g.kind rc.t = .root
      · have k2 := detach_keep g k1.good c
        obtain ⟨n3, s3, h3, f3⟩ := ihc _ k2.good (Nat.le_trans (detach_ksub c _).le hk1)
        refine ends_of_eq g n3 s3 ((Cs.keep (k1.trans g k2)).trans f3) (fun m hm => ?_)
        rw [go]; simp only [hc, hroot, ↓reduceIte]; exact h3 m hm
      · obtain ⟨n2, s2, h2, f2⟩ := hE _ k1.good hk1 c
        have p2 := (go_post g hg n2 (.destroyE c) k1.good).1
        have q2 := (destroy_ksub g n2 (abortE g .destroy c st)).1 c
        rw [h2 n2 (Nat.le_refl _)] at p2 q2
        obtain ⟨n3, s3, h3, f3⟩ := ihc s2 p2.good (Nat.le_trans q2.le hk1)
        refine ends_of_eq g (max n2 n3) s3 (((Cs.keep k1).trans f2).trans f3) (fun m hm => ?_)
        rw [go]; simp only [hc, hroot, ↓reduceIte]
        rw [h2 m (by omega)]; exact h3 m (by omega)

/-! ### Runs end, given that flushes from later rounds end -/

/-- Every flush from a well-formed state whose round counter is at least `c` ends. -/
def FlushEnds (c : Nat) : Prop := ∀ st : MS V X R, Good g st → c ≤ st.count → Ends g .flush st


/-- The functions of effects and CreateEffect end (sec-updatereaction, sec-createeffect), given
  that the flushes they call end: by induction on the bound of the templates that run when they
  are created, and on the structure of the program. -/
theorem exec_ends (hw : SpawnWF g) (hN : ∀ t, NoThrow (g.prog t)) (c : Nat) (hF : FlushEnds g c) (T : Nat) :
    (∀ p, SpawnBelow g T p → NoThrow p → ∀ st, Good g st → c ≤ st.count → Ends g (.exec p) st) ∧
      (∀ t, (g.kind t ≠ .user → t < T) → ∀ st, Good g st → c ≤ st.count → Ends g (.spawn t) st) := by
  induction T using Nat.strongRecOn with
  | _ T ih =>
  have hS : ∀ t, (g.kind t ≠ .user → t < T) → ∀ st, Good g st → c ≤ st.count → Ends g (.spawn t) st := by
    intro t ht st hs hc
    cases hsv : g.server with
    | true => exact ends_of_eq g 0 st (.refl g _) (fun m _ => by rw [go]; simp [hsv])
    | false =>
      cases hk : g.kind t with
      | user =>
        obtain ⟨p1, _, _, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        have ck : Cs g st (create t st) := .same g rfl rfl
        have kb := ensureBatch_keep g p1.good
        have ks := schedule_keep g kb.good st.next
        exact ends_of_eq g 0 (attach (topEff st) st.next (schedule (ensureBatch (create t st)) st.next)) (ck.trans (.keep (kb.trans g (ks.trans g (attach_keep g hg ks.good _ _)))))
          (fun m _ => by rw [go]; simp only [hsv, hk, Bool.false_eq_true, ↓reduceIte])
      | sync | root =>
        have ck : Cs g st (create t st) := .same g rfl rfl
        have hlt : t < T := ht (by rw [hk]; simp)
        obtain ⟨T', hb, hT'⟩ := hw t
        have hT'' : T' < T := Nat.lt_of_le_of_lt (hT' (by rw [hk]; simp)) hlt
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
        obtain ⟨n2, s2, h2, f2⟩ := (ih T' hT'').1 (g.prog t) hb (hN t) _ p3.good
          (post_count_le g p3 (post_count_le g p1 hc))
        have p4 := (go_post g hg n2 (.exec (g.prog t)) p3.good).1
        rw [h2 n2 (Nat.le_refl _)] at p4
        cases hx : s2.exc with
        | false =>
          refine ends_of_eq g n2 (attach (topEff st) st.next s2) (((ck.trans (startRun_cs g p1.good _)).trans f2).trans (.keep (attach_keep g hg p4.good _ _))) (fun m hm => ?_)
          rw [go]; simp only [hsv, hk, Bool.false_eq_true, ↓reduceIte]; rw [h2 m hm, hx]; rfl
        | true =>
          obtain ⟨n3, s3, h3, f3⟩ := (destroy_ends g hg (nKids s2) s2 p4.good (Nat.le_refl _)).1 st.next
          refine ends_of_eq g (max n2 n3) s3 (((ck.trans (startRun_cs g p1.good _)).trans f2).trans f3) (fun m hm => ?_)
          rw [go]; simp only [hsv, hk, Bool.false_eq_true, ↓reduceIte]
          rw [h2 m (by omega), hx]; exact h3 m (by omega)
  refine ⟨fun p => ?_, hS⟩
  induction p with
  | done td => exact fun _ _ st hs _ => ends_of_eq g 0 _ (commitRun_cs g hs td) (fun m _ => by rw [go])
  | throw => exact fun _ h => absurd h id
  | read s k ih' =>
    intro hp hq st hs hc
    have k0 := readE_keep g hg hs (tracksTop g st) s
    obtain ⟨n1, s1, h1, f1⟩ := ih' _ (hp _) (hq _) _ k0.good (keep_count_le g k0 hc)
    exact ends_of_eq g n1 s1 ((Cs.keep k0).trans f1) (fun m hm => by rw [go]; exact h1 m hm)
  | readU s k ih' =>
    intro hp hq st hs hc
    have k0 := readE_keep g hg hs false s
    obtain ⟨n1, s1, h1, f1⟩ := ih' _ (hp _) (hq _) _ k0.good (keep_count_le g k0 hc)
    exact ends_of_eq g n1 s1 ((Cs.keep k0).trans f1) (fun m hm => by rw [go]; exact h1 m hm)
  | write i v next ih' =>
    intro hp hq st hs hc
    have k0 := wr_keep g hs (tracksTop g st) i v
    obtain ⟨n1, s1, h1, f1⟩ := ih' hp hq _ k0.good (keep_count_le g k0 hc)
    exact ends_of_eq g n1 s1 ((Cs.keep k0).trans f1) (fun m hm => by rw [go]; exact h1 m hm)
  | assign d v next ih' =>
    intro hp hq st hs hc
    have k0 := asgE_keep g hg hs d v
    obtain ⟨n1, s1, h1, f1⟩ := ih' hp hq _ k0.good (keep_count_le g k0 hc)
    exact ends_of_eq g n1 s1 ((Cs.keep k0).trans f1) (fun m hm => by rw [go]; exact h1 m hm)
  | signal next ih' =>
    intro hp hq st hs hc
    have k0 := setRq_keep g hs (st := st)
    obtain ⟨n1, s1, h1, f1⟩ := ih' hp hq _ k0.good (keep_count_le g k0 hc)
    exact ends_of_eq g n1 s1 ((Cs.keep k0).trans f1) (fun m hm => by rw [go]; exact h1 m hm)
  | tracking k ih' =>
    intro hp hq st hs hc
    obtain ⟨n1, s1, h1, f1⟩ := ih' _ (hp _) (hq _) _ hs hc
    exact ends_of_eq g n1 s1 f1 (fun m hm => by rw [go]; exact h1 m hm)
  | spawn t next ih' =>
    intro hp hq st hs hc
    obtain ⟨n1, s1, h1, f1⟩ := hS t hp.1 st hs hc
    have p1 := (go_post g hg n1 (.spawn t) hs).1
    rw [h1 n1 (Nat.le_refl _)] at p1
    cases hx : s1.exc with
    | true =>
      exact ends_of_eq g n1 (abruptRun s1) (abruptRun_cs g f1 hx) (fun m hm => by rw [go]; simp only [h1 m hm, hx, ↓reduceIte])
    | false =>
      obtain ⟨n2, s2, h2, f2⟩ := ih' hp.2 hq s1 p1.good (post_count_le g p1 hc)
      refine ends_of_eq g (max n1 n2) s2 (f1.trans f2) (fun m hm => ?_)
      rw [go]; simp only [h1 m (by omega), hx, Bool.false_eq_true, ↓reduceIte]; exact h2 m (by omega)
  | flush next ih' =>
    intro hp hq st hs hc
    obtain ⟨n1, s1, h1, f1⟩ := hF st hs hc
    have p1 := (go_post g hg n1 .flush hs).1
    rw [h1 n1 (Nat.le_refl _)] at p1
    cases hx : s1.exc with
    | true =>
      exact ends_of_eq g n1 (abruptRun s1) (abruptRun_cs g f1 hx) (fun m hm => by rw [go]; simp only [h1 m hm, hx, ↓reduceIte])
    | false =>
      obtain ⟨n2, s2, h2, f2⟩ := ih' hp hq s1 p1.good (post_count_le g p1 hc)
      refine ends_of_eq g (max n1 n2) s2 (f1.trans f2) (fun m hm => ?_)
      rw [go]; simp only [h1 m (by omega), hx, Bool.false_eq_true, ↓reduceIte]; exact h2 m (by omega)

/-- RunEffect (sec-runeffect) ends, given that the flushes it calls end. -/
theorem runE_ends (hw : SpawnWF g) (hN : ∀ t, NoThrow (g.prog t)) (c : Nat) (hF : FlushEnds g c) (e : Nat) (st : MS V X R)
    (hs : Good g st) (hc : c ≤ st.count) : Ends g (.runE e) st := by
  cases hr : st.effs e with
  | none => exact ends_of_eq g 0 st (.refl g _) (fun m _ => by rw [go]; simp only [hr])
  | some r =>
    by_cases hd : r.dead = true
    · exact ends_of_eq g 0 st (.refl g _) (fun m _ => by rw [go]; simp only [hr, hd, ↓reduceIte])
    · have k0 := clearKids_keep g hs e
      obtain ⟨n1, s1, h1, f1⟩ := (destroy_ends g hg _ _ k0.good (Nat.le_refl _)).2 r.kids
      have p1 := (go_post g hg n1 (.destroyKids r.kids) k0.good).1
      rw [h1 n1 (Nat.le_refl _)] at p1
      have k2 := teardownE_keep g p1.good e
      cases hcond : ((teardownE g e s1).exc || !(teardownE g e s1).live e) with
      | true =>
        refine ends_of_eq g n1 (teardownE g e s1) (((Cs.keep k0).trans f1).trans (.keep k2)) (fun m hm => ?_)
        rw [go]; simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]; rw [h1 m hm]; simp only [hcond, ↓reduceIte]
      | false =>
        have hl : (teardownE g e s1).live e = true := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond; exact hcond.2
        obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e s1).next)
          (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
        obtain ⟨T, hb, _⟩ := hw r.t
        obtain ⟨n2, s3, h3, f2⟩ := (exec_ends g hg hw hN c hF T).1 _ hb (hN r.t) _ p3.good
          (post_count_le g p3 (keep_count_le g k2 (post_count_le g p1 (keep_count_le g k0 hc))))
        refine ends_of_eq g (max n1 n2) s3 ((((Cs.keep k0).trans f1).trans (.keep k2)).trans ((startRun_cs g k2.good e).trans f2)) (fun m hm => ?_)
        rw [go]; simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]; rw [h1 m (by omega)]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact h3 m (by omega)

/-- The rest of a round (step 5.c of sec-processbatch) ends, given that the flushes of the runs
  end: by induction on the effects of the round not visited yet. -/
theorem round_ends (hw : SpawnWF g) (hN : ∀ t, NoThrow (g.prog t)) (c : Nat) (hF : FlushEnds g c) (st : MS V X R)
    (hs : Good g st) (hc : c ≤ st.count) : Ends g .round st := by
  cases hx : st.exc with
  | true => exact ends_of_eq g 0 st (.refl g _) (fun m _ => by rw [go]; simp only [hx, ↓reduceIte])
  | false =>
  cases hf : st.frames with
  | nil => exact ends_of_eq g 0 st (.refl g _) (fun m _ => by rw [go]; simp only [hx, hf, Bool.false_eq_true, ↓reduceIte])
  | cons es fs =>
  induction es generalizing st with
  | nil =>
    exact ends_of_eq g 0 { st with frames := fs } (.same g rfl rfl)
      (fun m _ => by rw [go]; simp only [hx, hf, Bool.false_eq_true, ↓reduceIte])
  | cons e es ih =>
    have cf : Cs g st ({ st with frames := es :: fs } : MS V X R) := .same g rfl rfl
    have hs1 : Good g ({ st with frames := es :: fs } : MS V X R) := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
    -- the rest of the round from a state of the round, with no exception
    have hrest : ∀ S : MS V X R, Good g S → c ≤ S.count → S.frames = es :: fs → Ends g .round S := by
      intro S hS hcS hfS
      cases hxS : S.exc with
      | true => exact ends_of_eq g 0 S (.refl g _) (fun m _ => by rw [go]; simp only [hxS, ↓reduceIte])
      | false => exact ih S hS hcS hxS hfS
    cases hl : ({ st with frames := es :: fs } : MS V X R).live e with
    | false =>
      obtain ⟨n1, s1, h1, f1⟩ := hrest _ hs1 hc rfl
      refine ends_of_eq g n1 s1 (cf.trans f1) (fun m hm => ?_)
      rw [go, hf]; simp only [show (st.exc = true) = False from by simp [hx], ↓reduceIte]; simp only [hl, Bool.false_eq_true, ↓reduceIte]; exact h1 m hm
    | true =>
      have kd := (isDirtyE_ok g hg hs1 e).1
      have hcd : c ≤ (isDirtyE g e ({ st with frames := es :: fs } : MS V X R)).2.count :=
        keep_count_le g kd hc
      cases hd : (isDirtyE g e ({ st with frames := es :: fs } : MS V X R)).1 with
      | false =>
        obtain ⟨n1, s1, h1, f1⟩ := hrest _ kd.good hcd kd.frames
        refine ends_of_eq g n1 s1 ((cf.trans (.keep kd)).trans f1) (fun m hm => ?_)
        rw [go, hf]; simp only [show (st.exc = true) = False from by simp [hx], ↓reduceIte]; simp only [hl, hd, Bool.false_eq_true, ↓reduceIte]; exact h1 m hm
      | true =>
        obtain ⟨n1, s1, h1, f1⟩ := runE_ends g hg hw hN c hF e _ kd.good hcd
        have q1 := go_post g hg n1 (.runE e) kd.good
        rw [h1 n1 (Nat.le_refl _)] at q1
        cases hx1 : s1.exc with
        | true =>
          refine ends_of_eq g (n1 + 1) s1 ((cf.trans (.keep kd)).trans f1) (fun m hm => ?_)
          rw [go, hf]; simp only [show (st.exc = true) = False from by simp [hx], ↓reduceIte]; simp only [hl, hd, ↓reduceIte]
          rw [h1 m (by omega)]
          obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
          rw [go]; simp only [hx1, ↓reduceIte]
        | false =>
          have hf1 : s1.frames = es :: fs := by rw [(q1.2 hx1).1, kd.frames]
          obtain ⟨n2, s2, h2, f2⟩ := hrest s1 q1.1.good (post_count_le g q1.1 hcd) hf1
          refine ends_of_eq g (max n1 n2) s2 (((cf.trans (.keep kd)).trans f1).trans f2) (fun m hm => ?_)
          rw [go, hf]; simp only [show (st.exc = true) = False from by simp [hx], ↓reduceIte]; simp only [hl, hd, ↓reduceIte]; rw [h1 m (by omega)]
          exact h2 m (by omega)

/-! ### Flushes end -/

/-- A flush whose round counter is beyond the limit ends at once (step 5.a of sec-processbatch). -/
theorem flush_ends_base (c : Nat) (hc : g.limit < c) : FlushEnds g c := by
  intro st _ hcs
  have hlim : g.limit < st.count := Nat.lt_of_lt_of_le hc hcs
  refine ends_of_eq g 0 (go g 1 .flush st) (by rw [go]; split; exact .refl g _; split; exact .refl g _; split; exact .same g rfl rfl; exact ⟨Nat.le_refl _, fun _ => .inr hlim⟩) (fun m _ => ?_)
  rw [go, go]; simp only [hlim, ↓reduceIte]

/-- A flush ends if the flushes of later rounds end: its first round ends, and so does the rest
  of the flush, whose round counter is greater (sec-flushbatch, sec-processbatch). -/
theorem flush_ends_step (hw : SpawnWF g) (hN : ∀ t, NoThrow (g.prog t)) (c : Nat) (hF1 : FlushEnds g (c + 1)) : FlushEnds g c := by
  intro st hs hc
  by_cases hc1 : c + 1 ≤ st.count
  · exact hF1 st hs hc1
  have hceq : st.count = c := by omega
  by_cases hstop : (g.server = true ∨ st.exc = true) ∨ st.sched = [] ∨ g.limit < st.count
  · refine ends_of_eq g 0 (go g 1 .flush st) (by
      rw [go]
      split
      · exact .refl g _
      split
      · exact .refl g _
      split
      · exact .same g rfl rfl
      split
      · rename_i h; exact ⟨Nat.le_refl _, fun _ => .inr h⟩
      · simp_all) (fun m _ => ?_)
    rw [go, go]
    rcases hstop with (h | h) | h | h <;> simp [h]
  · simp only [not_or, Bool.not_eq_true] at hstop
    obtain ⟨⟨hsv, hx⟩, hsc, hlim⟩ := hstop
    have hle : st.count ≤ g.limit := by omega
    have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
    have hcS : c + 1 ≤ ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R).count := by
      show c + 1 ≤ st.count + 1; omega
    have c0 : Cs g st ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
      ⟨Nat.le_succ _, .inl⟩
    obtain ⟨n1, s1, h1, f1⟩ := round_ends g hg hw hN (c + 1) hF1 _ q0.1.good hcS
    have q1 := (go_post g hg n1 .round q0.1.good).1
    rw [h1 n1 (Nat.le_refl _)] at q1
    obtain ⟨n2, s2, h2, f2⟩ := hF1 s1 q1.good (post_count_le g q1 hcS)
    refine ends_of_eq g (max n1 n2) s2 ((c0.trans f1).trans f2) (fun m hm => ?_)
    rw [go]; simp only [hsv, show (st.exc = true) = False from by simp [hx], hsc, hlim, Bool.false_eq_true, ↓reduceIte]
    rw [h1 m (by omega)]; exact h2 m (by omega)

/-- Every flush ends (req reactivity.inv.termination): by induction on the rounds left before the
  limit. -/
theorem flush_ends (hw : SpawnWF g) (hN : ∀ t, NoThrow (g.prog t)) : FlushEnds g 0 := by
  have : ∀ j, FlushEnds g (g.limit + 1 - j) := by
    intro j
    induction j with
    | zero => exact flush_ends_base g hg (g.limit + 1) (by omega)
    | succ j ih =>
      by_cases hj : j < g.limit + 1
      · have e : g.limit + 1 - j = (g.limit + 1 - (j + 1)) + 1 := by omega
        rw [e] at ih
        exact flush_ends_step g hg hw hN _ ih
      · have e : g.limit + 1 - (j + 1) = g.limit + 1 - j := by omega
        rw [e]; exact ih
  have h := this (g.limit + 1)
  simpa using h

end machine

/-! ### On the host -/

section host
variable {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J)

/-- The same program with another amount of fuel for the operations of the machine. -/
def Cfg.withFuel (n : Nat) : Cfg V X R J := { c with fuel := n }

/-- **A flush throws only for a reason** (req batch.flushsync.idle, req batch.flushsync.callback,
  req tick.applies-pending). If no function of an effect throws, then with every large enough amount
  of fuel `flushSync()` returns undefined, unless the rounds of the flush exceeded the round limit
  (`effect_update_depth_exceeded`, req batch.depth-exceeded). -/
theorem flushNow_returns (hg : c.g.x.Acyclic) (hw : SpawnWF c.g) (hN : ∀ t, NoThrow (c.g.prog t)) {w : W V X R J} (h : Inv c w) :
    ∃ N, ∀ n, N ≤ n → (flushNow (c.withFuel n) w).2 = .ok c.undef ∨ c.g.limit < (go c.g n .flush w.m).count := by
  obtain ⟨N, res, hr, hc⟩ := flush_ends c.g hg hw hN w.m h.top.1 (Nat.zero_le _)
  refine ⟨N, fun n hn => ?_⟩
  rw [hr n hn]
  cases hx : res.exc with
  | false =>
    left
    unfold flushNow Cfg.withFuel
    split
    · simp [hr n hn, hx]
    · rfl
  | true =>
    right
    rcases hc.2 hx with h' | h'
    · rw [h.top.2.2.2.1] at h'; cases h'
    · exact h'

/-- **The promise of `tick()` resolves** (req tick.applies-pending, req tick.idle): under the same
  conditions, when the microtask of `tick()` has run, its promise is resolved with undefined and nothing
  is pending. -/
theorem tick_resolves (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (hw : SpawnWF c.g) (hN : ∀ t, NoThrow (c.g.prog t))
    {w : W V X R J} (h : Inv c w) {p : Nat} {q : List (MT V X J)} (hq : w.q = .tickGo p :: q) :
    ∃ N, ∀ n, N ≤ n → ((microtask (c.withFuel n) w).proms[p]? = some (PS.done (.ok c.undef)) ∧ Clean (microtask (c.withFuel n) w).m) ∨
      c.g.limit < (go c.g n .flush w.m).count := by
  have h0 : Inv c { w with q := q } := by
    exact ⟨h.top, h.cnt, h.sch, fun b hb => h.old b (by rw [hq]; exact List.mem_cons_of_mem _ hb),
      fun hb hs => by have := h.que hb hs; rw [hq] at this; simpa using this, h.set,
      fun p => Nat.le_trans (by simp only [owners, hq, List.filterMap_cons, tickOf, List.count_append, List.cons_append, List.count_cons]; omega) (h.one p),
      fun p hp => h.own p (by
        rw [mem_owners] at hp ⊢
        exact hp.imp_left (fun h => by rw [hq]; exact List.mem_cons_of_mem _ h)), h.evs⟩
  obtain ⟨N, hN'⟩ := flushNow_returns c hg hw hN h0
  refine ⟨N, fun n hn => (hN' n hn).imp_left fun hr => ?_⟩
  have h' : Inv (c.withFuel n) w := ⟨h.top, h.cnt, h.sch, h.old, h.que, h.set, h.one, h.own, h.evs⟩
  obtain ⟨hc, _⟩ := tick_settles (c.withFuel n) hg hsv h' (p := p) (q1 := []) (q2 := q) (by simpa using hq)
  refine ⟨?_, hc⟩
  obtain ⟨_, _, _, _, _, ht⟩ := microtask_ok (c.withFuel n) hg hsv h' (t := .tickGo p) (q := q) hq
  obtain ⟨_, _, _, _, h5⟩ := ht p rfl
  rw [hr] at h5; exact h5

/-- **The promise of `settled()` resolves to undefined** (req batch.settled) under the same conditions: a
  flush of its batch, whichever operation makes it, resolves it. -/
theorem settled_resolves_undefined (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (hw : SpawnWF c.g)
    (hN : ∀ t, NoThrow (c.g.prog t)) {w : W V X R J} (h : Inv c w) {p : Nat} (hp : w.settled = some p) :
    ∃ N, ∀ n, N ≤ n → (flushNow (c.withFuel n) w).1.proms[p]? = some (PS.done (.ok c.undef)) ∨
      c.g.limit < (go c.g n .flush w.m).count := by
  obtain ⟨N, hN'⟩ := flushNow_returns c hg hw hN h
  refine ⟨N, fun n hn => (hN' n hn).imp_left fun hr => ?_⟩
  have h' : Inv (c.withFuel n) w := ⟨h.top, h.cnt, h.sch, h.old, h.que, h.set, h.one, h.own, h.evs⟩
  exact (flushNow_applies (c.withFuel n) hg hsv h' hr).2.2.2 p hp

/-- **`flushSync(fn)` when the first flush throws** (step 3.a of sec-flush, req batch.flushsync.callback):
  `fn` is not called, and the exception propagates. -/
theorem flushSync_first_throws (call : W V X R J → W V X R J × Except J J) (w : W V X R J) {x : J}
    (h : (flushNow c { w with sync := true }).2 = .error x) :
    flushCall c call w = ({ (flushNow c { w with sync := true }).1 with sync := w.sync }, .error x) := by
  simp [flushCall, h]

end host

end SvelteReactivity.Pkg07Reactivity01
