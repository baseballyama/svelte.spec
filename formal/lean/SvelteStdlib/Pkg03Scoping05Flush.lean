/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-05: updates. The dependents of a store
  subscription run again when the store passes a new value (store.sub.update) and not when it passes an equal
  one (store.sub.equality).
-/
import SvelteStdlib.Pkg03Scoping05Proofs

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping05

/-! ## Effects and deriveds are not changed by StoreGet and by stores -/

/-- The same effects and deriveds. -/
def Keep (a b : St) : Prop := b.eff = a.eff ∧ b.der = a.der

theorem Keep.refl (a : St) : Keep a a := ⟨rfl, rfl⟩

theorem Keep.trans {a b c : St} (h : Keep a b) (k : Keep b c) : Keep a c := ⟨k.1.trans h.1, k.2.trans h.2⟩

theorem SFrame.keep {a b : St} (h : SFrame a b) : Keep a b := ⟨h.eff, h.der⟩

theorem keep_note (e : Ev) (st : St) : Keep st (note e st) := ⟨rfl, rfl⟩

theorem keep_silent (st : St) (x : Src) (v : Val) : Keep st (silent st x v) := (silent_frame st x v).keep

theorem keep_same {a b : St} (h1 : b.eff = a.eff) (h2 : b.der = a.der) : Keep a b := ⟨h1, h2⟩

theorem keep_setRec (st : St) (i n : Nat) (r : Rec) : Keep st (setRec st i n r) :=
  keep_same rfl rfl

theorem keep_touch (i n : Nat) (st : St) : Keep st (touch i n st) := by
  unfold touch; split
  · exact Keep.refl _
  · exact keep_same rfl rfl

theorem keep_callUnsub (cfg : Cfg) (md : Mode) (h : Nat) (st : St) : Keep st (callUnsub cfg md h st).2.2 := by
  unfold callUnsub
  dsimp only
  split
  · exact keep_same rfl rfl
  · exact ((keep_same rfl rfl : Keep st (setSub st h _)).trans (keep_note _ _)).trans
      (sexec_frame _ _ _ _ _ _).keep

theorem keep_release (cfg : Cfg) (md : Mode) (i n : Nat) (st : St) : Keep st (release cfg md i n st).2.2 := by
  unfold release
  dsimp only
  split
  · exact Keep.refl _
  · exact (keep_same rfl rfl : Keep st (setRec st i n _)).trans (keep_callUnsub _ _ _ _)

theorem keep_subscribeTo (cfg : Cfg) (md : Mode) (h : Nat) (st : St) : Keep st (subscribeTo cfg md h st).2.2 := by
  unfold subscribeTo
  dsimp only
  split
  · have k := (sexec_frame cfg md.untrack (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h) st).keep
    split
    · exact k
    · exact k
    · exact k.trans (keep_same rfl rfl)
  · exact Keep.refl _

theorem keep_newSub (st : St) (i n s : Nat) (t : Bool) : Keep st (newSub st i n s t) :=
  keep_same rfl rfl

theorem keep_openRec (cfg : Cfg) (i n s : Nat) (st : St) : Keep st (openRec cfg i n s st) := by
  unfold openRec
  have k : Keep st (if cfg.fixed then silent st (.rcd i n) .undef else st) := by
    split
    · exact keep_silent _ _ _
    · exact Keep.refl _
  exact (((k.trans (keep_newSub _ i n s false)).trans (keep_setRec _ _ _ _)).trans
    (keep_note _ _)).trans (keep_note _ _)

theorem keep_clearRec (i n : Nat) (v : Val) (st : St) : Keep st (clearRec i n v st) := by
  unfold clearRec
  exact (((keep_silent _ _ _).trans (keep_setRec _ _ _ _)).trans (keep_note _ _)).trans (keep_note _ _)

theorem keep_peek (cfg : Cfg) (md : Mode) (i n s : Nat) (st : St) : Keep st (peek cfg md i n s st).2.2 := by
  have k := ((keep_newSub st i n s true).trans (keep_note (.peek st.nsub s) _)).trans (keep_subscribeTo cfg md st.nsub _)
  unfold peek
  dsimp only
  split <;> rename_i e1 <;> rw [e1] at k
  · exact k
  · rename_i st1
    have k2 := keep_callUnsub cfg md st.nsub st1
    split <;> rename_i e2 <;> rw [e2] at k2 <;> exact k.trans k2

theorem keep_reopen (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (ds : List Dep) (st : St) :
    Keep st (reopen cfg md i n v ds st).2.2 := by
  unfold reopen
  split
  · split <;> exact keep_clearRec _ _ _ _
  · rename_i s _
    have k := (keep_openRec cfg i n s st).trans (keep_subscribeTo cfg md st.nsub _)
    dsimp only
    split <;> rename_i e1 <;> rw [e1] at k
    · exact k
    · exact k.trans (keep_same rfl rfl)

theorem keep_storeGet (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (st : St) : Keep st (storeGet cfg md i n v st).2.2 := by
  unfold storeGet
  dsimp only
  split
  · exact Keep.refl _
  · have t := keep_touch i n st
    split
    · split
      · exact t
      · split
        · exact t.trans (keep_peek _ _ _ _ _ _)
        · exact t
    · split
      · exact t.trans (keep_note _ _)
      · have k := (t.trans (keep_note (.change i n v) _)).trans (keep_release cfg md i n _)
        split <;> rename_i e1 <;> rw [e1] at k
        · exact k
        · exact k.trans (keep_reopen _ _ _ _ _ _ _)

theorem keep_callSet (cfg : Cfg) (md : Mode) (s : Nat) (v : Val) (st : St) : Keep st (callSet cfg md s v st).2.2 := by
  unfold callSet
  split
  · exact (keep_note _ _).trans (sexec_frame _ _ _ _ _ _).keep
  · exact Keep.refl _

theorem keep_assignName (cfg : Cfg) (md : Mode) (i n k : Nat) (v : Val) (st : St) :
    Keep st (assignName cfg md i n k v st).2.2 := by
  have g := (setSrc_frame md st (.sig k) v).keep
  unfold assignName
  split <;> rename_i e0 <;> rw [e0] at g
  · exact g
  · split
    · have k := (g.trans (keep_note (.assign i n v) _)).trans (keep_release cfg md i n _)
      split <;> rename_i e1 <;> rw [e1] at k
      · exact k
      · unfold dropRec
        exact ((k.trans (keep_silent _ _ _)).trans (keep_setRec _ _ _ _)).trans (keep_note _ _)
    · exact g

theorem keep_releaseAll (cfg : Cfg) (i : Nat) (ns : List Nat) : ∀ st, Keep st (releaseAll cfg i ns st) := by
  induction ns with
  | nil => intro st; exact Keep.refl _
  | cons n ns ih =>
    intro st
    unfold releaseAll
    dsimp only
    split
    · exact (keep_release _ _ _ _ _).trans (ih _)
    · exact ((keep_release _ _ _ _ _).trans (keep_note _ _)).trans (ih _)

theorem keep_close (cfg : Cfg) (i : Nat) (st : St) : Keep st (close cfg i st) := by
  unfold close
  split
  · exact Keep.refl _
  · refine (((keep_note (.destroy i) st).trans (keep_releaseAll cfg i (st.keys i).reverse _)).trans ?_).trans (keep_note _ _)
    exact ⟨rfl, rfl⟩

variable {cfg : Cfg}

/-! ## A value passed by the store -/

/-- What a call of the subscriber of the open subscription of a record does outside the evaluation of a
    derived: Set of the source (sec-set) with SafeEquals. A value that is not equal gives the source a new
    version, and an equal one changes no version. -/
theorem run_versions {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) {md : Mode} (hd : md.der = false) {i n h s : Nat} {v : Val}
    (hu : (st.tbl i n).unsub = some h) (hs : (st.sub h).s = s) :
    (passRun cfg md s h v st).1 = .ok .undef ∧
    (safeEq (st.cell (.rcd i n)).val v = true → ∀ x, ((passRun cfg md s h v st).2.cell x).ver = (st.cell x).ver) ∧
    (safeEq (st.cell (.rcd i n)).val v = false →
      ((passRun cfg md s h v st).2.cell (.rcd i n)).ver = (st.cell (.rcd i n)).ver + 1 ∧
      ((passRun cfg md s h v st).2.cell (.rcd i n)).val = v) := by
  have I := hr.inv hf
  have u := I.uns i n h hu
  have c := I.cur i n h u.1
  unfold passRun
  dsimp only
  rw [ite_eq_left ⟨c.1, hs⟩, c.2.2.2.1, u.2.2.1, c.2.1, c.2.2.1, u.1]
  simp only [Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, and_false]
  unfold setSrc; rw [hd]
  cases he : safeEq (st.cell (.rcd i n)).val v with
  | true =>
    simp only [Bool.false_eq_true, ite_false, srcEq, he, ite_true]
    refine ⟨trivial, fun _ x => ?_, fun h' => absurd h' (by simp)⟩
    dsimp only [note]; split <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, srcEq, he]
    exact ⟨trivial, fun h' => absurd h' (by simp), fun _ => ⟨by simp [note, writeSrc, upd], by simp [note, writeSrc, upd]⟩⟩

theorem same_obj {a : Val} {o : Nat} (h : a.same (.obj o)) : a = .obj o := by
  rcases h with h | h
  · exact h
  · exact absurd h.2 (by simp [Val.zero])

/-- store.sub.equality, objects: when the store passes the object that it passed last (or any other value
    after an object), the source gets a new version, so its dependents are out of date
    (`store_update`). -/
theorem equality_object {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) {md : Mode} (hd : md.der = false) {i n h s o : Nat} {v : Val}
    (hu : (st.tbl i n).unsub = some h) (hs : (st.sub h).s = s) (hl : lastRun h st.log = some (.obj o)) :
    ((passRun cfg md s h v st).2.cell (.rcd i n)).ver = (st.cell (.rcd i n)).ver + 1 := by
  have I := hr.inv hf
  have c := (I.cur i n h (I.uns i n h hu).1).2.2.2.2.2
  rw [hl] at c
  exact ((run_versions hr hf hd hu hs).2.2 (by rw [same_obj c]; rfl)).1

/-- store.sub.equality, primitive values: when the store passes again the primitive value that it passed last,
    also `NaN` after `NaN`, no version changes (`no_update`: then no dependent runs). -/
theorem equality_primitive {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) {md : Mode} (hd : md.der = false) {i n h s : Nat} {v : Val}
    (hu : (st.tbl i n).unsub = some h) (hs : (st.sub h).s = s) (hl : lastRun h st.log = some v) (hv : v.object = none) :
    safeEq (st.cell (.rcd i n)).val v = true ∧ ∀ x, ((passRun cfg md s h v st).2.cell x).ver = (st.cell x).ver := by
  have I := hr.inv hf
  have c := (I.cur i n h (I.uns i n h hu).1).2.2.2.2.2
  rw [hl] at c
  have e : safeEq (st.cell (.rcd i n)).val v = true := by
    rcases c with c | c
    · rw [c]; cases v <;> simp_all [safeEq, strictEq, Val.object]
    · have c1 : (st.cell (.rcd i n)).val.zero = true := c.1
      have c2 : v.zero = true := c.2
      revert c1 c2
      generalize (st.cell (.rcd i n)).val = a
      intro c1 c2
      cases a <;> simp_all [safeEq, strictEq, Val.zero]
  exact ⟨e, (run_versions hr hf hd hu hs).2.1 e⟩

/-! ## Dependents are found and run -/

/-- A dependency on a source that has got a newer version since it was recorded. -/
def Stale (st : St) (ds : List Dep) : Prop := ∃ d ∈ ds, ∃ x, d.on = .src x ∧ d.ver < (st.cell x).ver

theorem Stale.grow {a b : St} (g : Grow a b) {ds : List Dep} (h : Stale a ds) : Stale b ds := by
  obtain ⟨d, h1, x, h2, h3⟩ := h; exact ⟨d, h1, x, h2, Nat.lt_of_lt_of_le h3 (g.ver x)⟩

theorem depsOk_stale {rf : Nat → St → St} (hrf : ∀ j st, Grow st (rf j st)) (ds : List Dep) :
    ∀ st, Stale st ds → (depsOk rf ds st).1 = false := by
  induction ds with
  | nil => intro st ⟨d, h, _⟩; simp at h
  | cons d ds ih =>
    intro st ⟨d', h1, x, h2, h3⟩
    rcases List.mem_cons.1 h1 with rfl | h1
    · unfold depsOk; rw [h2]; simp only
      rw [ite_eq_right (Nat.ne_of_gt h3)]
    · unfold depsOk
      split
      · split
        · exact ih st ⟨d', h1, x, h2, h3⟩
        · rfl
      · dsimp only; split
        · exact ih _ (Stale.grow (hrf _ _) ⟨d', h1, x, h2, h3⟩)
        · rfl

/-- The log has grown, and has the event among the new ones. -/
def New (a b : St) (e : Ev) : Prop := ∃ l, b.log = l ++ a.log ∧ e ∈ l

theorem New.right {a b c : St} {e : Ev} (h : New a b e) (g : Grow b c) : New a c e := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h3⟩ := g.log
  exact ⟨l' ++ l, by rw [h3, h1]; simp, List.mem_append_right _ h2⟩

theorem New.left {a b c : St} {e : Ev} (g : Grow a b) (h : New b c e) : New a c e := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h3⟩ := g.log
  exact ⟨l ++ l', by rw [h1, h3]; simp, List.mem_append_left _ h2⟩

theorem new_note (e : Ev) (st : St) : New st (note e st) e := ⟨[e], rfl, by simp⟩

theorem runEff_new (e : Nat) (st : St) : New st (runEff cfg e st) (.runE e) := by
  have g0 := (steps_runTear (cfg := cfg) (C := []) e st).grow
  unfold runEff
  dsimp only
  revert g0
  generalize runTear cfg e st = st0
  intro g0
  have s1 : Steps cfg [] (note (.runE e) st0) (execAll cfg .effect (cfg.eff e) (note (.runE e) st0)).2.2 :=
    steps_execAll _ _ _ fun x hx => .eff e (by simp [note]) hx
  have g1 := s1.grow
  revert g1
  generalize execAll cfg .effect (cfg.eff e) (note (.runE e) st0) = r
  intro g1
  have n1 : New st r.2.2 (.runE e) := ((new_note _ st0).left g0).right g1
  split
  · refine (n1.right (grow_setEff _ _ _)).right (steps_lives (C := []) _ _ fun l hl c hc => ?_).grow
    subst hc
    exact fun x hx => .life e _ c (g1.mem (by simp [note])) hl hx
  · exact ((n1.right (grow_setEff _ _ _)).right (grow_setEff _ _ _)).right (grow_note _ _)

theorem grow_commit (st : St) (d : Nat) (r : Res) (ds : List Dep) : Grow st (commit st d r ds) := by
  unfold commit; dsimp only; split <;> exact grow_same rfl rfl (Nat.le_refl _) rfl

/-- Either the effect is as it was, or it has run or has been destroyed since. -/
def Waits (e : Nat) (a b : St) : Prop :=
  ((b.eff e).alive = true ∧ (b.eff e).deps = (a.eff e).deps) ∨ New a b (.runE e) ∨ New a b (.stop e)

theorem steps_waits {C : List Code} {e : Nat} {a b : St} (ha : (a.eff e).alive = true) (h : Steps cfg C a b) : Waits e a b := by
  have keep : ∀ {b c : St}, Waits e a b → Grow b c → c.eff e = b.eff e → Waits e a c := by
    intro b c h g k
    rcases h with h | h | h
    · left; rw [k]; exact h
    · exact .inr (.inl (h.right g))
    · exact .inr (.inr (h.right g))
  induction h with
  | refl => exact .inl ⟨ha, rfl⟩
  | note st e' he _ ih => exact keep ih (grow_note _ _) rfl
  | sig st md i v _ ih => exact keep ih (setSrc_frame _ _ _ _).grow (by rw [(setSrc_frame _ _ _ _).eff])
  | storeGet st md i n v ho _ ih => exact keep ih (grow_storeGet _ _ _ _ _ _) (by rw [(keep_storeGet cfg md i n v st).1])
  | callSet st md s v _ ih => exact keep ih (grow_callSet _ _ _ _ _) (by rw [(keep_callSet cfg md s v st).1])
  | assign st md i n k v _ ih => exact keep ih (grow_assignName _ _ _ _ _ _ _) (by rw [(keep_assignName cfg md i n k v st).1])
  | commit st0 st d r ds _ _ _ _ ih =>
    unfold Pkg03Scoping05.commit; dsimp only
    split <;> exact keep ih (grow_same rfl rfl (Nat.le_refl _) rfl) rfl
  | mount st e' he _ ih =>
    by_cases h : e' = e
    · subst h
      rcases ih with ih | ih | ih
      · rw [ih.1] at he; simp at he
      · exact .inr (.inl ((ih.right (grow_setEff _ _ _)).right (grow_note _ _)))
      · exact .inr (.inr ((ih.right (grow_setEff _ _ _)).right (grow_note _ _)))
    · exact keep ih ((grow_setEff _ _ _).trans (grow_note _ _)) (by simp [Pkg03Scoping05.note, setEff, upd, Ne.symm h])
  | stop st e' he hst ih =>
    by_cases h : e' = e
    · subst h; exact .inr (.inr ((new_note _ _).left (hst.grow.trans (grow_setEff _ _ _))))
    · exact keep ih ((grow_setEff _ _ _).trans (grow_note _ _)) (by simp [Pkg03Scoping05.note, setEff, upd, Ne.symm h])
  | disarm st e' _ ih =>
    by_cases h : e' = e
    · subst h
      rcases ih with ih | ih | ih
      · left; simpa [setEff, upd] using ih
      · exact .inr (.inl (ih.right (grow_setEff _ _ _)))
      · exact .inr (.inr (ih.right (grow_setEff _ _ _)))
    · exact keep ih (grow_setEff _ _ _) (by simp [setEff, upd, Ne.symm h])
  | ran st st' e' ds h1 _ hg ih ih' =>
    by_cases h : e' = e
    · subst h; exact .inr (.inl ((((new_note _ st).left h1.grow).right hg).right (grow_setEff _ _ _)))
    · exact keep ih' (grow_setEff _ _ _) (by simp [setEff, upd, Ne.symm h])
  | begin st p v f _ ih => exact keep ih (grow_same rfl rfl (Nat.le_refl _) rfl) rfl
  | close st i _ ih => exact keep ih (grow_close _ _ _) (by rw [(keep_close cfg i st).1])

theorem visit_runs {e : Nat} {st : St} (ha : (st.eff e).alive = true) (hs : Stale st (st.eff e).deps) :
    New st (visit cfg st e) (.runE e) := by
  unfold visit
  rw [ite_eq_left ha]
  split
  · exact runEff_new _ _
  · dsimp only
    have h1 := depsOk_stale (rf := fun j st => (readDer cfg cfg.nDer .handler j st).2.2)
      (fun j st => (steps_readDer (C := []) _ _ _ _).grow) _ _ hs
    have h2 := (steps_depsOk (C := []) (cfg := cfg) (rf := fun j st => (readDer cfg cfg.nDer .handler j st).2.2)
      (fun j st => steps_readDer _ _ _ _) (st.eff e).deps st).grow
    rw [h1]; exact (runEff_new _ _).left h2

theorem visits_run {e : Nat} {a : St} (ha : (a.eff e).alive = true) (hs : Stale a (a.eff e).deps) (es : List Nat) :
    ∀ st, Steps cfg [] a st → e ∈ es → New a (es.foldl (visit cfg) st) (.runE e) ∨ New a (es.foldl (visit cfg) st) (.stop e) := by
  induction es with
  | nil => intro st _ h; simp at h
  | cons e' es ih =>
    intro st h he
    have s1 : Steps cfg [] a (visit cfg st e') := h.trans (steps_visit _ _)
    rcases List.mem_cons.1 he with rfl | he
    · have g := (steps_visits (cfg := cfg) (C := []) es (visit cfg st e)).grow
      rcases steps_waits ha h with w | w | w
      · left; exact ((visit_runs w.1 (by rw [w.2]; exact hs.grow h.grow)).left h.grow).right g
      · exact .inl ((w.right (steps_visit (C := []) st e).grow).right g)
      · exact .inr ((w.right (steps_visit (C := []) st e).grow).right g)
    · exact ih _ s1 he

theorem batch_grow_flush (hl : 0 < cfg.limit) (st : St) : Grow (batch cfg st) (flush cfg st) := by
  have : ∀ y : St, Grow y { y with view := [], flushing := false } := fun y => grow_same rfl rfl (Nat.le_refl _) rfl
  refine Grow.trans ?_ (this _)
  obtain ⟨k, hk⟩ : ∃ k, cfg.limit = k + 1 := ⟨cfg.limit - 1, by omega⟩
  rw [hk]; unfold rounds; dsimp only
  split
  · exact Grow.refl _
  · exact (steps_rounds (C := []) _ _).grow

/-- A flush runs every effect that depends on a source with a newer version, unless the flush destroys
    the effect first. -/
theorem flush_runs {e : Nat} {st : St} (hl : 0 < cfg.limit) (he : e < cfg.nEff) (ha : (st.eff e).alive = true)
    (hs : Stale st (st.eff e).deps) : New st (flush cfg st) (.runE e) ∨ New st (flush cfg st) (.stop e) := by
  have b : New st (batch cfg st) (.runE e) ∨ New st (batch cfg st) (.stop e) :=
    visits_run ha hs _ _ (.begin st [] st.prev true .refl) (List.mem_range.2 he)
  have g : Grow (batch cfg st) (flush cfg st) := by
    have : ∀ y : St, Grow y { y with view := [], flushing := false } := fun y => grow_same rfl rfl (Nat.le_refl _) rfl
    refine Grow.trans ?_ (this _)
    obtain ⟨k, hk⟩ : ∃ k, cfg.limit = k + 1 := ⟨cfg.limit - 1, by omega⟩
    rw [hk]; unfold rounds; dsimp only
    split
    · exact Grow.refl _
    · exact (steps_rounds (C := []) _ _).grow
  exact b.imp (·.right g) (·.right g)

/-! ## An evaluation makes the reaction depend on the store -/

/-- The run of the code from the state evaluates the store subscription `n` of the existing instance `i`,
    without an exception. -/
inductive Reads (cfg : Cfg) (rd : Mode → Nat → St → Res × List Dep × St) (md : Mode) (i n : Nat) : Code → St → Prop where
  | here (v w : Val) (k : Res → Code) (st st' : St) (ds : List Dep) : storeGet cfg md i n v st = (.ok w, ds, st') → st.gone i = false →
      Reads cfg rd md i n (.act (.store i n v) k) st
  | later (a : Act) (k : Res → Code) (st : St) : Reads cfg rd md i n (k (doAct cfg rd md a st).1) (doAct cfg rd md a st).2.2 →
      Reads cfg rd md i n (.act a k) st

/-- store.sub.update, the dependency: the run of a derived or an effect (`md.tr`) that evaluates the store
    subscription has the source of the record among its dependencies, with a version that is not
    newer than that of the source. -/
theorem evaluation_recorded {b : Nat} {md : Mode} (ht : md.tr = true) {i n : Nat} {c : Code} {st : St}
    (h : Reads cfg (readDer cfg b) md i n c st) :
    ∃ d ∈ (exec cfg (readDer cfg b) md c st).2.1, d.on = .src (.rcd i n) ∧
      d.ver ≤ ((exec cfg (readDer cfg b) md c st).2.2.cell (.rcd i n)).ver := by
  have gr : ∀ (c : Code) (st : St), Grow st (exec cfg (readDer cfg b) md c st).2.2 := by
    intro c
    induction c with
    | ret v => intro st; exact Grow.refl _
    | throw v => intro st; exact Grow.refl _
    | act a k ih =>
      intro st
      have : Grow st (doAct cfg (readDer cfg b) md a st).2.2 :=
        (steps_doAct (C := [.act a fun _ => .ret .undef]) (steps_readDer b) md a st (.code _ List.mem_cons_self (.here _))).grow
      exact this.trans (ih _ _)
  induction h with
  | here v w k st st' ds e hg =>
    obtain ⟨_, _, _, d, hd⟩ := storeGet_post e hg
    refine ⟨⟨.src (.rcd i n), (st'.cell (.rcd i n)).ver, .code⟩, ?_, rfl, ?_⟩
    · simp only [exec, doAct, e, List.mem_append]; left
      rw [hd]; simp [track, ht]
    · have := (gr (k (.ok w)) st').ver (.rcd i n)
      simpa only [exec, doAct, e] using this
  | later a k st _ ih =>
    obtain ⟨d, h1, h2, h3⟩ := ih
    exact ⟨d, by simp only [exec, List.mem_append]; exact .inr h1, h2, h3⟩

/-- Code changes no effect. -/
theorem depsOk_eff {rf : Nat → St → St} (h : ∀ j st, (rf j st).eff = st.eff) (ds : List Dep) :
    ∀ st, (depsOk rf ds st).2.eff = st.eff := by
  induction ds with
  | nil => intro st; rfl
  | cons d ds ih =>
    intro st; unfold depsOk
    split
    · split
      · exact ih _
      · rfl
    · dsimp only; split
      · rw [ih, h]
      · exact h _ _

theorem exec_eff {rd : Mode → Nat → St → Res × List Dep × St} (hrd : ∀ md d st, (rd md d st).2.2.eff = st.eff) (md : Mode) (c : Code) :
    ∀ st, (exec cfg rd md c st).2.2.eff = st.eff := by
  induction c with
  | ret v => intro st; rfl
  | throw v => intro st; rfl
  | act a k ih =>
    intro st
    have : (doAct cfg rd md a st).2.2.eff = st.eff := by
      cases a with
      | sig i => rfl
      | put i v => exact (setSrc_frame _ _ _ _).eff
      | der d => exact hrd _ _ _
      | store i n v => exact (keep_storeGet cfg md i n v st).1
      | set s v => exact (keep_callSet cfg md s v st).1
      | assign i n k v => exact (keep_assignName cfg md i n k v st).1
      | say v => rfl
    exact (ih _ _).trans this

theorem readDer_eff (b : Nat) : ∀ md d st, (readDer cfg b md d st).2.2.eff = st.eff := by
  induction b with
  | zero => intro md d st; rfl
  | succ b ih =>
    intro md d st
    unfold readDer
    split
    · split
      · exact exec_eff ih _ _ _
      · dsimp only
        have hc : (if (st.der b).ran then depsOk (fun j st => (readDer cfg b .handler j st).2.2) (st.der b).deps st else (false, st)).2.eff = st.eff := by
          split
          · exact depsOk_eff (fun j st => ih _ _ _) _ _
          · rfl
        revert hc
        generalize (if (st.der b).ran then depsOk (fun j st => (readDer cfg b .handler j st).2.2) (st.der b).deps st else (false, st)) = c
        intro hc
        split
        · exact hc
        · have cm : ∀ (y : St) r ds, (commit y b r ds).eff = y.eff := by
            intro y r ds; unfold commit; dsimp only; split <;> rfl
          rw [cm]; exact (exec_eff ih _ _ _).trans hc
    · exact ih _ _ _

theorem runTear_eff (e : Nat) (st : St) : ((runTear cfg e st).eff e).alive = (st.eff e).alive := by
  unfold runTear
  split
  · dsimp only; split
    · simp [setEff, upd]
    · have ne : ∀ r y, (noteErr r y).eff = y.eff := by intro r y; unfold noteErr; split <;> rfl
      rw [ne]; unfold execAll; rw [exec_eff (readDer_eff _)]; simp [note, setEff, upd]
  · rfl

/-- store.sub.update, the dependency of effects: after an effect (also a template effect or a block) has run
    and evaluated the store subscription, it depends on the source of the record, unless what
    it created or destroyed has run it again or destroyed it. -/
theorem effect_depends {e i n : Nat} {st : St} (ha : (st.eff e).alive = true)
    (h : Reads cfg (readDer cfg cfg.nDer) .effect i n (cfg.eff e) (note (.runE e) (runTear cfg e st))) :
    (((runEff cfg e st).eff e).alive = true ∧ ∃ d ∈ ((runEff cfg e st).eff e).deps, d.on = .src (.rcd i n) ∧
      d.ver ≤ ((runEff cfg e st).cell (.rcd i n)).ver) ∨
    New (note (.runE e) (runTear cfg e st)) (runEff cfg e st) (.runE e) ∨
    New (note (.runE e) (runTear cfg e st)) (runEff cfg e st) (.stop e) := by
  obtain ⟨d, h1, h2, h3⟩ := evaluation_recorded rfl h
  have a0 := (runTear_eff (cfg := cfg) e st).trans ha
  have s1 : Steps cfg [] (note (.runE e) (runTear cfg e st)) (execAll cfg .effect (cfg.eff e) (note (.runE e) (runTear cfg e st))).2.2 :=
    steps_execAll _ _ _ fun x hx => .eff e (by simp [note]) hx
  have a1 : ((execAll cfg .effect (cfg.eff e) (note (.runE e) (runTear cfg e st))).2.2.eff e).alive = true := by
    unfold execAll; rw [exec_eff (readDer_eff _)]; exact a0
  have g1 := s1.grow
  have h1' : d ∈ (execAll cfg .effect (cfg.eff e) (note (.runE e) (runTear cfg e st))).2.1 := h1
  have h3' : d.ver ≤ ((execAll cfg .effect (cfg.eff e) (note (.runE e) (runTear cfg e st))).2.2.cell (.rcd i n)).ver := h3
  unfold runEff
  dsimp only
  revert a1 g1 h1' h3'
  generalize execAll cfg .effect (cfg.eff e) (note (.runE e) (runTear cfg e st)) = r
  intro a1 g1 h1' h3'
  have fin : ∀ z, Steps cfg [] (setEff r.2.2 e { r.2.2.eff e with sched := false, armed := true, deps := r.2.1 }) z →
      ((z.eff e).alive = true ∧ ∃ d ∈ (z.eff e).deps, d.on = .src (.rcd i n) ∧ d.ver ≤ (z.cell (.rcd i n)).ver) ∨
      New (note (.runE e) (runTear cfg e st)) z (.runE e) ∨ New (note (.runE e) (runTear cfg e st)) z (.stop e) := by
    intro z hz
    have g2 := g1.trans (grow_setEff r.2.2 e { r.2.2.eff e with sched := false, armed := true, deps := r.2.1 })
    rcases steps_waits (e := e) (by simpa [setEff, upd] using a1) hz with w | w | w
    · refine .inl ⟨w.1, d, by rw [w.2]; simpa [setEff, upd] using h1', h2, Nat.le_trans h3' (hz.grow.ver _)⟩
    · exact .inr (.inl (w.left g2))
    · exact .inr (.inr (w.left g2))
  split
  · refine fin _ (steps_lives _ _ fun l hl c hc => ?_)
    subst hc
    exact fun x hx => .life e _ c (g1.mem (by simp [note])) hl hx
  · exact fin _ (.note _ _ rfl (.disarm _ _ .refl))

/-- store.sub.update: at any point of a run, let an effect (a template effect, a block or a user effect)
    depend on the source of a store subscription that has an open subscription, and let the
    store pass a value that is not equal (SafeEquals) to the last one, outside the evaluation of a derived.
    Whatever steps follow, the next flush has run the effect, or the effect has been destroyed. -/
theorem store_update {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) (hl : 0 < cfg.limit) {md : Mode} (hd : md.der = false)
    {i n h s : Nat} {v : Val} (hu : (st.tbl i n).unsub = some h) (hs : (st.sub h).s = s) (hv : safeEq (st.cell (.rcd i n)).val v = false)
    {e : Nat} (he : e < cfg.nEff) (ha : (st.eff e).alive = true) {d : Dep} (hm : d ∈ (st.eff e).deps) (ho : d.on = .src (.rcd i n))
    (hd' : d.ver ≤ (st.cell (.rcd i n)).ver) {C : List Code} {st2 : St} (h2 : Steps cfg C (passRun cfg md s h v st).2 st2) :
    New (passRun cfg md s h v st).2 (flush cfg st2) (.runE e) ∨ New (passRun cfg md s h v st).2 (flush cfg st2) (.stop e) := by
  have f := passRun_frame cfg md s h v st
  have rv := (run_versions hr hf hd hu hs (v := v)).2.2 hv
  have g := (steps_flush (cfg := cfg) (C := []) st2).grow
  have sl : Stale (passRun cfg md s h v st).2 (st.eff e).deps := ⟨d, hm, _, ho, by rw [rv.1]; omega⟩
  rcases steps_waits (e := e) (by rw [f.eff]; exact ha) h2 with w | w | w
  · have := flush_runs hl he w.1 (by rw [w.2, f.eff]; exact sl.grow h2.grow)
    exact this.imp (·.left h2.grow) (·.left h2.grow)
  · exact .inl (w.right g)
  · exact .inr (w.right g)

/-- store.sub.update for deriveds: a read of a derived whose last evaluation depends on a source with a
    newer version (such as the source of a store subscription after the store has passed a new
    value, `run_versions`) evaluates its function again. -/
theorem derived_updated (b : Nat) : ∀ {md : Mode} {d : Nat} {st : St}, d < b → md.tear = false → Stale st (st.der d).deps →
    New st (readDer cfg b md d st).2.2 (.evalD d) := by
  induction b with
  | zero => intro md d st h; omega
  | succ b ih =>
    intro md d st h ht hs
    unfold readDer
    by_cases e : d = b
    · subst e
      rw [ite_eq_left rfl, ite_eq_right (by rw [ht]; simp)]
      dsimp only
      have hc : (if (st.der d).ran then depsOk (fun j st => (readDer cfg d .handler j st).2.2) (st.der d).deps st else (false, st)).1 = false ∧
          Grow st (if (st.der d).ran then depsOk (fun j st => (readDer cfg d .handler j st).2.2) (st.der d).deps st else (false, st)).2 := by
        split
        · exact ⟨depsOk_stale (fun j st => (steps_readDer (C := []) _ _ _ _).grow) _ _ hs,
            (steps_depsOk (C := []) (cfg := cfg) (fun j st => steps_readDer _ _ _ _) _ _).grow⟩
        · exact ⟨rfl, Grow.refl _⟩
      revert hc
      generalize (if (st.der d).ran then depsOk (fun j st => (readDer cfg d .handler j st).2.2) (st.der d).deps st else (false, st)) = c
      intro hc
      rw [ite_eq_right (by rw [hc.1]; simp)]
      have s1 : Steps cfg [] (note (.evalD d) c.2) (exec cfg (readDer cfg d) .derived (cfg.der d) (note (.evalD d) c.2)).2.2 :=
        steps_exec (steps_readDer d) _ _ _ fun x hx => .der d (by simp [note]) hx
      exact (((new_note (.evalD d) c.2).left hc.2).right s1.grow).right (grow_commit _ _ _ _)
    · rw [ite_eq_right e]; exact ih (by omega) ht hs

/-- An evaluation of a derived gives it a new version exactly if the result is not that of the last
    evaluation; an effect or a derived that depends on it is then out of date in the same way
    (`depsOk`). -/
theorem commit_version (st : St) (d : Nat) (r : Res) (ds : List Dep) :
    ((commit st d r ds).der d).ver = (if (st.der d).ran && sameRes (st.der d).res r then (st.der d).ver else (st.der d).ver + 1) ∧
    ((commit st d r ds).der d).deps = ds := by
  unfold commit; dsimp only; split <;> simp [setDer, upd]

/-- Either the derived is as it was, or it has been evaluated since. -/
def DerWaits (j : Nat) (a b : St) : Prop := b.der j = a.der j ∨ New a b (.evalD j)

theorem steps_derWaits {C : List Code} {j : Nat} {a b : St} (h : Steps cfg C a b) : DerWaits j a b := by
  have keep : ∀ {b c : St}, DerWaits j a b → Grow b c → c.der = b.der → DerWaits j a c := by
    intro b c h g k
    rcases h with h | h
    · left; rw [k]; exact h
    · exact .inr (h.right g)
  induction h with
  | refl => exact .inl rfl
  | note st e' he _ ih => exact keep ih (grow_note _ _) rfl
  | sig st md i v _ ih => exact keep ih (setSrc_frame _ _ _ _).grow (setSrc_frame _ _ _ _).der
  | storeGet st md i n v ho _ ih => exact keep ih (grow_storeGet _ _ _ _ _ _) (keep_storeGet cfg md i n v st).2
  | callSet st md s v _ ih => exact keep ih (grow_callSet _ _ _ _ _) (keep_callSet cfg md s v st).2
  | assign st md i n k v _ ih => exact keep ih (grow_assignName _ _ _ _ _ _ _) (keep_assignName cfg md i n k v st).2
  | commit st st' d r ds h1 _ hg ih ih' =>
    by_cases h : d = j
    · subst h; exact .inr ((((new_note _ st).left h1.grow).right hg).right (grow_commit _ _ _ _))
    · rcases ih' with w | w
      · left; rw [← w]; unfold Pkg03Scoping05.commit; dsimp only; split <;> simp [setDer, upd, Ne.symm h]
      · exact .inr (w.right (grow_commit _ _ _ _))
  | mount st e' he _ ih => exact keep ih ((grow_setEff _ _ _).trans (grow_note _ _)) rfl
  | stop st e' he _ ih => exact keep ih ((grow_setEff _ _ _).trans (grow_note _ _)) rfl
  | disarm st e' _ ih => exact keep ih (grow_setEff _ _ _) rfl
  | ran st st' e' ds _ _ _ _ ih' => exact keep ih' (grow_setEff _ _ _) rfl
  | begin st p v f _ ih => exact keep ih (grow_same rfl rfl (Nat.le_refl _) rfl) rfl
  | close st i _ ih => exact keep ih (grow_close _ _ _) (keep_close cfg i st).2

/-- Along the steps of a run the version of an evaluated derived grows, and while it stays the result stays. -/
theorem steps_derRes {C : List Code} {j : Nat} {a b : St} (ha : (a.der j).ran = true) (h : Steps cfg C a b) :
    (b.der j).ran = true ∧ (a.der j).ver ≤ (b.der j).ver ∧ ((b.der j).ver = (a.der j).ver → (b.der j).res = (a.der j).res) := by
  induction h with
  | refl => exact ⟨ha, Nat.le_refl _, fun _ => rfl⟩
  | note st e' he _ ih => exact ih
  | sig st md i v _ ih => rw [(setSrc_frame md st (.sig i) v).der]; exact ih
  | storeGet st md i n v ho _ ih => rw [(keep_storeGet cfg md i n v st).2]; exact ih
  | callSet st md s v _ ih => rw [(keep_callSet cfg md s v st).2]; exact ih
  | assign st md i n k v _ ih => rw [(keep_assignName cfg md i n k v st).2]; exact ih
  | commit st0 st d r ds _ _ _ _ ih =>
    unfold Pkg03Scoping05.commit; dsimp only
    by_cases h : j = d
    · subst h; split
      · simpa [setDer, upd] using ih
      · refine ⟨by simp [setDer, upd], ?_, ?_⟩ <;> simp only [setDer, upd, ite_true] <;> omega
    · split <;> simpa [setDer, upd, h] using ih
  | mount st e' he _ ih => exact ih
  | stop st e' he _ ih => exact ih
  | disarm st e' _ ih => exact ih
  | ran st st' e' ds _ _ _ _ ih' => exact ih'
  | begin st p v f _ ih => exact ih
  | close st i _ ih => rw [(keep_close cfg i st).2]; exact ih

/-- How a visit brings a derived up to date (`depsOk`). -/
def refresh (cfg : Cfg) (j : Nat) (st : St) : St := (readDer cfg cfg.nDer .handler j st).2.2

theorem refresh_steps (C : List Code) (j : Nat) (st : St) : Steps cfg C st (refresh cfg j st) := steps_readDer _ _ _ _

/-- The comparison of the dependencies stops at one that is out of date, or it brings the derived up to
    date and finds the version `w`. -/
theorem depsOk_through {j w : Nat} {f : By} (ds : List Dep) : ∀ y, ⟨.der j, w, f⟩ ∈ ds →
    (depsOk (refresh cfg) ds y).1 = false ∨
    ∃ l r, ds = l ++ ⟨.der j, w, f⟩ :: r ∧ ((refresh cfg j (depsOk (refresh cfg) l y).2).der j).ver = w ∧
      Grow (refresh cfg j (depsOk (refresh cfg) l y).2) (depsOk (refresh cfg) ds y).2 := by
  induction ds with
  | nil => intro y h; simp at h
  | cons d ds ih =>
    intro y h
    rcases List.mem_cons.1 h with rfl | hm
    · by_cases hv : ((refresh cfg j y).der j).ver = w
      · refine .inr ⟨[], ds, rfl, hv, ?_⟩
        show Grow (refresh cfg j y) _
        unfold depsOk; dsimp only; rw [ite_eq_left hv]
        exact (steps_depsOk (C := []) (refresh_steps []) _ _).grow
      · left; unfold depsOk; dsimp only; rw [ite_eq_right hv]
    · obtain ⟨o, w', f'⟩ := d
      cases o with
      | src x =>
        by_cases hv : (y.cell x).ver = w'
        · have e : ∀ m, depsOk (refresh cfg) (⟨.src x, w', f'⟩ :: m) y = depsOk (refresh cfg) m y := by
            intro m; conv => lhs; unfold depsOk
            dsimp only; rw [ite_eq_left hv]
          rcases ih y hm with k | ⟨l, r, h1, h2, h3⟩
          · left; rw [e]; exact k
          · exact .inr ⟨⟨.src x, w', f'⟩ :: l, r, by rw [h1]; rfl, by rw [e]; exact h2, by rw [e, e]; exact h3⟩
        · left; unfold depsOk; dsimp only; rw [ite_eq_right hv]
      | der j' =>
        by_cases hv : ((refresh cfg j' y).der j').ver = w'
        · have e : ∀ m, depsOk (refresh cfg) (⟨.der j', w', f'⟩ :: m) y = depsOk (refresh cfg) m (refresh cfg j' y) := by
            intro m; conv => lhs; unfold depsOk
            dsimp only; rw [ite_eq_left hv]
          rcases ih (refresh cfg j' y) hm with k | ⟨l, r, h1, h2, h3⟩
          · left; rw [e]; exact k
          · exact .inr ⟨⟨.der j', w', f'⟩ :: l, r, by rw [h1]; rfl, by rw [e]; exact h2, by rw [e, e]; exact h3⟩
        · left; unfold depsOk; dsimp only; rw [ite_eq_right hv]

/-- The state in which the first batch of a flush of `a` visits the effect `e`. -/
def atVisit (cfg : Cfg) (e : Nat) (a : St) : St :=
  (List.range e).foldl (visit cfg) { a with view := a.prev, prev := [], flushing := true }

theorem batch_split {e : Nat} (he : e < cfg.nEff) (a : St) :
    ∃ es : List Nat, batch cfg a = es.foldl (visit cfg) (visit cfg (atVisit cfg e a) e) := by
  obtain ⟨k, hk⟩ : ∃ k, cfg.nEff = e + 1 + k := ⟨cfg.nEff - (e + 1), by omega⟩
  refine ⟨(List.range k).map (e + 1 + ·), ?_⟩
  unfold batch atVisit
  rw [hk, List.range_add, List.foldl_append, List.range_succ, List.foldl_append]; rfl

/-- store.sub.update through a derived: let an effect depend on a derived, which depends on the source of a store
    subscription, and let the store pass a value that is not equal to the last one. Then the next
    flush runs the effect, or destroys it, or it has evaluated the derived again at the visit of the
    effect, before that comparison ends, and its result is still the one that the effect has seen.
    (`l`: the dependencies of the effect that are compared before the derived.) -/
theorem store_update_derived {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) (hl : 0 < cfg.limit) {md : Mode} (hd : md.der = false)
    {i n h s : Nat} {v : Val} (hu : (st.tbl i n).unsub = some h) (hs : (st.sub h).s = s) (hv : safeEq (st.cell (.rcd i n)).val v = false)
    {e j : Nat} {f : By} (he : e < cfg.nEff) (hj : j < cfg.nDer) (ha : (st.eff e).alive = true) (hn : (st.der j).ran = true)
    (hm : ⟨.der j, (st.der j).ver, f⟩ ∈ (st.eff e).deps)
    {d : Dep} (hm' : d ∈ (st.der j).deps) (ho : d.on = .src (.rcd i n)) (hd' : d.ver ≤ (st.cell (.rcd i n)).ver) :
    let a := (passRun cfg md s h v st).2
    New a (flush cfg a) (.runE e) ∨ New a (flush cfg a) (.stop e) ∨
    ∃ l r, (st.eff e).deps = l ++ ⟨.der j, (st.der j).ver, f⟩ :: r ∧
      let y := refresh cfg j (depsOk (refresh cfg) l (atVisit cfg e a)).2
      New a y (.evalD j) ∧ Grow y (flush cfg a) ∧ (y.der j).res = (st.der j).res := by
  intro a
  have fr : SFrame st a := passRun_frame cfg md s h v st
  have rv := (run_versions hr hf hd hu hs (v := v)).2.2 hv
  have sl : Stale a (a.der j).deps := by
    rw [fr.der]; exact ⟨d, hm', _, ho, by show _ < ((passRun cfg md s h v st).2.cell _).ver; rw [rv.1]; omega⟩
  have g : Grow (batch cfg a) (flush cfg a) := batch_grow_flush hl a
  obtain ⟨es, hes⟩ := batch_split he a
  have s0 : Steps cfg [] a (atVisit cfg e a) := (Steps.begin a [] a.prev true .refl).trans (steps_visits _ _)
  have g1 : Grow (visit cfg (atVisit cfg e a) e) (flush cfg a) := by
    rw [hes] at g; exact (steps_visits (C := []) es _).grow.trans g
  have gv := (steps_visit (cfg := cfg) (C := []) (atVisit cfg e a) e).grow
  rcases steps_waits (e := e) (by rw [fr.eff]; exact ha) s0 with w | w | w
  · rw [fr.eff] at w
    revert g1 gv
    unfold visit
    rw [ite_eq_left w.1]
    split
    · intro g1 _; exact .inl (((runEff_new _ _).left s0.grow).right g1)
    · dsimp only
      have hd0 := depsOk_through (cfg := cfg) (st.eff e).deps (atVisit cfg e a) hm
      have sd : Steps cfg [] (atVisit cfg e a) (depsOk (refresh cfg) (st.eff e).deps (atVisit cfg e a)).2 := steps_depsOk (refresh_steps []) _ _
      rw [show (fun j st => (readDer cfg cfg.nDer .handler j st).2.2) = refresh cfg from rfl, w.2]
      by_cases k : (depsOk (refresh cfg) (st.eff e).deps (atVisit cfg e a)).1 = true
      · rw [ite_eq_left k]
        intro g1 _
        rcases hd0 with k' | ⟨l, r, h1, h2, h3⟩
        · rw [k] at k'; simp at k'
        · refine .inr (.inr ⟨l, r, h1, ?_⟩)
          have sl' : Steps cfg [] a (depsOk (refresh cfg) l (atVisit cfg e a)).2 := s0.trans (steps_depsOk (refresh_steps []) _ _)
          have sy := sl'.trans (refresh_steps [] j _)
          refine ⟨?_, h3.trans g1, ?_⟩
          · rcases steps_derWaits (j := j) sl' with w1 | w1
            · exact (derived_updated cfg.nDer hj rfl (by rw [w1]; exact sl.grow sl'.grow)).left sl'.grow
            · exact w1.right (refresh_steps [] j _).grow
          · have := (steps_derRes (j := j) (by rw [fr.der]; exact hn) sy).2.2
            rw [fr.der] at this; exact this h2
      · rw [ite_eq_right k]
        intro g1 _
        exact .inl (((runEff_new _ _).left (s0.grow.trans sd.grow)).right g1)
  · exact .inl ((w.right gv).right g1)
  · exact .inr (.inl ((w.right gv).right g1))

/-! ## Nothing runs without a new version -/

/-- The dependency is up to date; a derived has a number below `b` and has been evaluated. -/
def UpTo (b : Nat) (st : St) (d : Dep) : Prop :=
  match d.on with
  | .src x => (st.cell x).ver = d.ver
  | .der j => j < b ∧ (st.der j).ran = true ∧ (st.der j).ver = d.ver

/-- Every reaction is up to date: no effect is new, and all recorded versions are the current ones. -/
structure Settled (cfg : Cfg) (st : St) : Prop where
  eff : ∀ e, (st.eff e).alive = true → (st.eff e).sched = false ∧ ∀ d ∈ (st.eff e).deps, UpTo cfg.nDer st d
  der : ∀ j, (st.der j).ran = true → ∀ d ∈ (st.der j).deps, UpTo j st d

theorem Settled.of {a b : St} (h : Settled cfg a) (h1 : b.eff = a.eff) (h2 : b.der = a.der) (h3 : ∀ x, (b.cell x).ver = (a.cell x).ver) :
    Settled cfg b := by
  have u : ∀ k d, UpTo k a d → UpTo k b d := by
    intro k d hd; unfold UpTo at *; split <;> simp_all
  exact ⟨fun e he => by rw [h1] at he ⊢; exact ⟨(h.eff e he).1, fun d hd => u _ _ ((h.eff e he).2 d hd)⟩,
    fun j hj d hd => by rw [h2] at hj hd; exact u _ _ (h.der j hj d hd)⟩

theorem depsOk_settled {rf : Nat → St → St} {b : Nat} {st : St} (hrf : ∀ j, j < b → (st.der j).ran = true → rf j st = st) (ds : List Dep)
    (h : ∀ d ∈ ds, UpTo b st d) : depsOk rf ds st = (true, st) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d (by simp)
    have ih := ih fun d hd => h d (by simp [hd])
    unfold UpTo at hd
    unfold depsOk
    split <;> rename_i heq <;> simp only [heq] at hd
    · rw [ite_eq_left hd]; exact ih
    · dsimp only; rw [hrf _ hd.1 hd.2.1, ite_eq_left hd.2.2]; exact ih

theorem readDer_settled {st : St} (h : Settled cfg st) (b : Nat) : ∀ j, j < b → (st.der j).ran = true →
    (readDer cfg b .handler j st).2.2 = st := by
  induction b with
  | zero => intro j hj; omega
  | succ b ih =>
    intro j hj hr
    unfold readDer
    by_cases e : j = b
    · subst e
      rw [ite_eq_left rfl]
      rw [ite_eq_right (by simp [Mode.handler])]
      dsimp only
      have hc : (if (st.der j).ran then depsOk (fun k st => (readDer cfg j .handler k st).2.2) (st.der j).deps st else (false, st)) = (true, st) := by
        rw [ite_eq_left hr]; exact depsOk_settled (b := j) ih _ (h.der j hr)
      simp only [hc, ite_true]
    · rw [ite_eq_right e]; exact ih j (by omega) hr

theorem visits_settled {st : St} (h : Settled cfg st) (es : List Nat) : es.foldl (visit cfg) st = st := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have : visit cfg st e = st := by
      unfold visit; split
      · rename_i ha
        have k := h.eff e ha
        rw [ite_eq_right (by rw [k.1]; simp)]
        dsimp only
        rw [depsOk_settled (b := cfg.nDer) (readDer_settled h _) _ k.2]
        simp
      · rfl
    rw [List.foldl_cons, this]; exact ih

/-- A flush runs nothing when every reaction is up to date. -/
theorem flush_settled {st : St} (h : Settled cfg st) : (flush cfg st).log = st.log := by
  have b : ∀ y, Settled cfg y → batch cfg y = { y with view := y.prev, prev := [], flushing := true } := fun y hy =>
    visits_settled (st := { y with view := y.prev, prev := [], flushing := true }) (hy.of rfl rfl fun _ => rfl) _
  show (rounds cfg cfg.limit st).log = st.log
  cases cfg.limit with
  | zero => rfl
  | succ k =>
    unfold rounds; dsimp only
    rw [b st h]
    split
    · rfl
    · rename_i hn; exact absurd rfl hn

/-- store.sub.equality: when every reaction is up to date and the store passes a value equal to the
    last one (the same primitive value, or `NaN` after `NaN`), the next flush runs no effect and
    evaluates no derived. -/
theorem no_update {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) (hq : Settled cfg st) {md : Mode} (hd : md.der = false)
    {i n h s : Nat} {v : Val} (hu : (st.tbl i n).unsub = some h) (hs : (st.sub h).s = s) (hl : lastRun h st.log = some v)
    (hv : v.object = none) :
    (flush cfg (passRun cfg md s h v st).2).log = (passRun cfg md s h v st).2.log ∧
    ∃ l, (passRun cfg md s h v st).2.log = l ++ st.log ∧ ∀ e ∈ l, e.fromStore = true := by
  have f := passRun_frame cfg md s h v st
  exact ⟨flush_settled (hq.of f.eff f.der (equality_primitive hr hf hd hu hs hl hv).2), f.log⟩

/-- store.sub.equality: when the store passes again the object that it passed last, the next flush runs
    every effect that depends on the store subscription (or has destroyed it). -/
theorem object_update {st : St} (hr : Reach cfg st) (hf : cfg.fixed = true) (hl : 0 < cfg.limit) {md : Mode} (hd : md.der = false)
    {i n h s o : Nat} (hu : (st.tbl i n).unsub = some h) (hs : (st.sub h).s = s) (ho : lastRun h st.log = some (.obj o))
    {e : Nat} (he : e < cfg.nEff) (ha : (st.eff e).alive = true) {d : Dep} (hm : d ∈ (st.eff e).deps) (hx : d.on = .src (.rcd i n))
    (hd' : d.ver ≤ (st.cell (.rcd i n)).ver) :
    New (passRun cfg md s h (.obj o) st).2 (flush cfg (passRun cfg md s h (.obj o) st).2) (.runE e) ∨
    New (passRun cfg md s h (.obj o) st).2 (flush cfg (passRun cfg md s h (.obj o) st).2) (.stop e) := by
  have I := hr.inv hf
  have c := (I.cur i n h (I.uns i n h hu).1).2.2.2.2.2
  rw [ho] at c
  exact store_update hr hf hl hd hu hs (by rw [same_obj c]; rfl) he ha hm hx hd' (C := []) .refl

end Pkg03Scoping05
end SvelteStdlib
