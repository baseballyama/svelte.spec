/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-05: the steps of the machine of
  Pkg03Scoping05.lean.

  `Steps cfg C a b`: the state `b` is reached from `a` by steps of the model. Everything that the
  model runs (code, deriveds, effects, flushes, whole programs) is made of these steps
  (`steps_runOps`), so a property that every step keeps holds at every point of every run at which
  the code of a component evaluates a store subscription.
-/
import SvelteStdlib.Pkg03Scoping05

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping05

/-! ## What the code of a store changes -/

/-- The events that the code of a store adds to the log. -/
def Ev.fromStore : Ev → Bool
  | .run _ _ _ _ => true
  | .stale _ _ => true
  | .refused _ _ => true
  | .got _ _ => true
  | _ => false

/-- What the code of a store leaves: the subscription tables, the instances, the effects and the
    deriveds; of the subscriptions only the value kept by step 4 of StoreGet changes, the versions
    only grow, and the log only gets calls of the functions that `subscribe` received. -/
structure SFrame (a b : St) : Prop where
  tbl : b.tbl = a.tbl
  keys : b.keys = a.keys
  gone : b.gone = a.gone
  nsub : b.nsub = a.nsub
  eff : b.eff = a.eff
  der : b.der = a.der
  flushing : b.flushing = a.flushing
  sub : ∀ h, ∃ v, b.sub h = { a.sub h with got := v }
  ver : ∀ x, (a.cell x).ver ≤ (b.cell x).ver
  log : ∃ l, b.log = l ++ a.log ∧ ∀ e ∈ l, e.fromStore = true

theorem SFrame.refl (a : St) : SFrame a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ⟨_, rfl⟩, fun _ => Nat.le_refl _, [], rfl, by simp⟩

theorem SFrame.trans {a b c : St} (h : SFrame a b) (k : SFrame b c) : SFrame a c := by
  obtain ⟨l1, e1, p1⟩ := h.log
  obtain ⟨l2, e2, p2⟩ := k.log
  refine ⟨k.tbl.trans h.tbl, k.keys.trans h.keys, k.gone.trans h.gone, k.nsub.trans h.nsub,
    k.eff.trans h.eff, k.der.trans h.der, k.flushing.trans h.flushing, fun x => ?_,
    fun x => Nat.le_trans (h.ver x) (k.ver x), l2 ++ l1, by simp [e1, e2], ?_⟩
  · obtain ⟨v, hv⟩ := h.sub x
    obtain ⟨w, hw⟩ := k.sub x
    exact ⟨w, by rw [hw, hv]⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact p2 e he
    · exact p1 e he

theorem ver_silent (st : St) (x y : Src) (v : Val) : ((silent st x v).cell y).ver = (st.cell y).ver := by
  simp only [silent, upd]; split <;> simp_all

theorem ver_setSrc (md : Mode) (st : St) (x y : Src) (v : Val) :
    (st.cell y).ver ≤ ((setSrc md st x v).2.cell y).ver := by
  unfold setSrc
  split
  · exact Nat.le_refl _
  · split
    · split <;> exact Nat.le_refl _
    · simp only [writeSrc, upd]; split <;> simp_all

theorem setSrc_frame (md : Mode) (st : St) (x : Src) (v : Val) : SFrame st (setSrc md st x v).2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y => ver_setSrc md st x y v, ?_⟩ <;>
    (unfold setSrc; split; · first | rfl | exact fun h => ⟨_, rfl⟩ | exact ⟨[], rfl, by simp⟩)
  all_goals (split; · split <;> first | rfl | exact fun h => ⟨_, rfl⟩ | exact ⟨[], rfl, by simp⟩)
  all_goals first | rfl | exact fun h => ⟨_, rfl⟩ | exact ⟨[], rfl, by simp⟩

theorem note_frame {e : Ev} (he : e.fromStore = true) (st : St) : SFrame st (note e st) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ⟨_, rfl⟩, fun _ => Nat.le_refl _, [e], rfl, by simp [he]⟩

theorem silent_frame (st : St) (x : Src) (v : Val) : SFrame st (silent st x v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ⟨_, rfl⟩, fun y => by rw [ver_silent]; exact Nat.le_refl _,
    [], rfl, by simp⟩

theorem got_frame (st : St) (h : Nat) (v : Val) : SFrame st (setSub st h { st.sub h with got := v }) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k => ?_, fun _ => Nat.le_refl _, [], rfl, by simp⟩
  by_cases hk : k = h
  · subst hk; exact ⟨v, by simp [setSub, upd]⟩
  · exact ⟨(st.sub k).got, by simp [setSub, upd, hk]⟩

theorem passRun_frame (cfg : Cfg) (md : Mode) (s h : Nat) (v : Val) (st : St) :
    SFrame st (passRun cfg md s h v st).2 := by
  unfold passRun
  dsimp only
  split
  · split
    · exact (got_frame st h v).trans (note_frame rfl _)
    · split
      · exact note_frame rfl _
      · split
        · exact (silent_frame _ _ _).trans (note_frame rfl _)
        · have k := setSrc_frame md st (.rcd (st.sub h).i (st.sub h).n) v
          split <;> rename_i heq <;> rw [heq] at k <;> exact k.trans (note_frame rfl _)
  · exact SFrame.refl _

/-- A property that writes of signals, changes of the memory of the store and calls of the functions
    that it received keep is kept by the code of a store. -/
theorem sexec_ind {cfg : Cfg} {md : Mode} {b : By} {s : Nat} {P : St → Prop}
    (sig : ∀ st i v, P st → P (setSrc md st (.sig i) v).2)
    (mem : ∀ st m, P st → P { st with mem := upd st.mem s m })
    (run : ∀ st h v, P st → P (passRun cfg md s h v st).2)
    (c : SCode) : ∀ st, P st → P (sexec cfg md b s c st).2.2 := by
  induction c with
  | ret r => intro st h; exact h
  | throw v => intro st h; exact h
  | cur k ih => intro st h; exact ih _ _ h
  | keep v k ih => intro st h; exact ih _ (mem _ _ h)
  | opens k ih => intro st h; exact ih _ _ h
  | hold l k ih => intro st h; exact ih _ (mem _ _ h)
  | read i k ih => intro st h; exact ih _ _ h
  | write i v k ih => intro st h; exact ih _ _ (sig _ _ _ h)
  | run g v k ih => intro st h; exact ih _ _ (run _ _ _ h)

theorem sexec_frame (cfg : Cfg) (md : Mode) (b : By) (s : Nat) (c : SCode) (st : St) :
    SFrame st (sexec cfg md b s c st).2.2 :=
  sexec_ind (P := SFrame st)
    (fun _ i v h => h.trans (setSrc_frame _ _ _ _))
    (fun _ _ h => h.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨_, rfl⟩, fun _ => Nat.le_refl _, [], rfl, by simp⟩)
    (fun _ g v h => h.trans (passRun_frame _ _ _ _ _ _)) c st (SFrame.refl st)

/-- The code of a store throws only values of its own (the exceptions of its writes are values that it
    receives), so never an error of Svelte. -/
theorem sexec_err (cfg : Cfg) (md : Mode) (b : By) (s : Nat) (c : SCode) :
    ∀ st e, (sexec cfg md b s c st).1 = .error e → ∃ v, e = .user v := by
  induction c with
  | ret r => intro st e h; simp [sexec] at h
  | throw v => intro st e h; simp [sexec] at h; exact ⟨v, h.symm⟩
  | cur k ih => intro st e h; exact ih _ _ _ h
  | keep v k ih => intro st e h; exact ih _ _ h
  | opens k ih => intro st e h; exact ih _ _ _ h
  | hold l k ih => intro st e h; exact ih _ _ h
  | read i k ih => intro st e h; exact ih _ _ _ h
  | write i v k ih => intro st e h; exact ih _ _ _ h
  | run g v k ih => intro st e h; exact ih _ _ _ h

/-- Without tracking (Untrack, sec-untrack) the code of a store records no dependency. -/
theorem sexec_untracked (cfg : Cfg) (md : Mode) (hm : md.tr = false) (b : By) (s : Nat) (c : SCode) :
    ∀ st, (sexec cfg md b s c st).2.1 = [] := by
  induction c with
  | ret r => intro st; rfl
  | throw v => intro st; rfl
  | cur k ih => intro st; exact ih _ _
  | keep v k ih => intro st; exact ih _
  | opens k ih => intro st; exact ih _ _
  | hold l k ih => intro st; exact ih _
  | read i k ih => intro st; simp [sexec, track, hm, ih]
  | write i v k ih => intro st; exact ih _ _
  | run g v k ih => intro st; exact ih _ _

/-- The dependencies that a method of a store records carry the name of the method. -/
theorem sexec_by (cfg : Cfg) (md : Mode) (b : By) (s : Nat) (c : SCode) :
    ∀ st, ∀ d ∈ (sexec cfg md b s c st).2.1, d.from_ = b := by
  induction c with
  | ret r => intro st d hd; simp [sexec] at hd
  | throw v => intro st d hd; simp [sexec] at hd
  | cur k ih => intro st; exact ih _ _
  | keep v k ih => intro st; exact ih _
  | opens k ih => intro st; exact ih _ _
  | hold l k ih => intro st; exact ih _
  | read i k ih =>
    intro st d hd
    simp only [sexec, List.mem_append] at hd
    rcases hd with hd | hd
    · unfold track at hd; split at hd <;> simp at hd; rw [hd]
    · exact ih _ _ _ hd
  | write i v k ih => intro st; exact ih _ _
  | run g v k ih => intro st; exact ih _ _

/-! ## Growth -/

/-- The log gets events and loses none; versions, the count of subscriptions and the destroyed
    instances only grow. -/
structure Grow (a b : St) : Prop where
  log : ∃ l, b.log = l ++ a.log
  ver : ∀ x, (a.cell x).ver ≤ (b.cell x).ver
  nsub : a.nsub ≤ b.nsub
  gone : ∀ i, a.gone i = true → b.gone i = true

theorem Grow.refl (a : St) : Grow a a := ⟨⟨[], rfl⟩, fun _ => Nat.le_refl _, Nat.le_refl _, fun _ h => h⟩

theorem Grow.trans {a b c : St} (h : Grow a b) (k : Grow b c) : Grow a c := by
  obtain ⟨l1, e1⟩ := h.log
  obtain ⟨l2, e2⟩ := k.log
  exact ⟨⟨l2 ++ l1, by simp [e1, e2]⟩, fun x => Nat.le_trans (h.ver x) (k.ver x), Nat.le_trans h.nsub k.nsub,
    fun i hi => k.gone i (h.gone i hi)⟩

theorem Grow.mem {a b : St} (h : Grow a b) {e : Ev} (he : e ∈ a.log) : e ∈ b.log := by
  obtain ⟨l, hl⟩ := h.log; rw [hl]; exact List.mem_append_right _ he

theorem SFrame.grow {a b : St} (h : SFrame a b) : Grow a b :=
  ⟨h.log.elim fun l hl => ⟨l, hl.1⟩, h.ver, Nat.le_of_eq h.nsub.symm, fun i hi => by rw [h.gone]; exact hi⟩

theorem grow_note (e : Ev) (st : St) : Grow st (note e st) :=
  ⟨⟨[e], rfl⟩, fun _ => Nat.le_refl _, Nat.le_refl _, fun _ h => h⟩

theorem grow_silent (st : St) (x : Src) (v : Val) : Grow st (silent st x v) := (silent_frame st x v).grow

/-- A change of parts of the state that `Grow` does not speak about. -/
theorem grow_same {a b : St} (h1 : b.log = a.log) (h2 : b.cell = a.cell) (h3 : a.nsub ≤ b.nsub) (h4 : b.gone = a.gone) :
    Grow a b := ⟨⟨[], h1⟩, fun x => by rw [h2]; exact Nat.le_refl _, h3, fun i hi => by rw [h4]; exact hi⟩

theorem grow_setRec (st : St) (i n : Nat) (r : Rec) : Grow st (setRec st i n r) :=
  grow_same rfl rfl (Nat.le_refl _) rfl

theorem grow_setEff (st : St) (e : Nat) (r : EffS) : Grow st (setEff st e r) :=
  grow_same rfl rfl (Nat.le_refl _) rfl

theorem grow_touch (i n : Nat) (st : St) : Grow st (touch i n st) := by
  unfold touch; split
  · exact Grow.refl _
  · exact grow_same rfl rfl (Nat.le_refl _) rfl

theorem grow_callUnsub (cfg : Cfg) (md : Mode) (h : Nat) (st : St) : Grow st (callUnsub cfg md h st).2.2 := by
  unfold callUnsub
  dsimp only
  split
  · exact grow_same rfl rfl (Nat.le_refl _) rfl
  · exact ((grow_same rfl rfl (Nat.le_refl _) rfl : Grow st (setSub st h _)).trans (grow_note _ _)).trans
      (sexec_frame _ _ _ _ _ _).grow

theorem grow_release (cfg : Cfg) (md : Mode) (i n : Nat) (st : St) : Grow st (release cfg md i n st).2.2 := by
  unfold release
  dsimp only
  split
  · exact Grow.refl _
  · exact (grow_same rfl rfl (Nat.le_refl _) rfl : Grow st (setRec st i n _)).trans (grow_callUnsub _ _ _ _)

theorem grow_subscribeTo (cfg : Cfg) (md : Mode) (h : Nat) (st : St) : Grow st (subscribeTo cfg md h st).2.2 := by
  unfold subscribeTo
  dsimp only
  split
  · have k := (sexec_frame cfg md.untrack (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h) st).grow
    split
    · exact k
    · exact k
    · exact k.trans (grow_same rfl rfl (Nat.le_refl _) rfl)
  · exact Grow.refl _

theorem grow_newSub (st : St) (i n s : Nat) (t : Bool) : Grow st (newSub st i n s t) :=
  grow_same rfl rfl (Nat.le_succ _) rfl

theorem grow_openRec (cfg : Cfg) (i n s : Nat) (st : St) : Grow st (openRec cfg i n s st) := by
  unfold openRec
  have k : Grow st (if cfg.fixed then silent st (.rcd i n) .undef else st) := by
    split
    · exact grow_silent _ _ _
    · exact Grow.refl _
  exact (((k.trans (grow_newSub _ i n s false)).trans (grow_setRec _ _ _ _)).trans
    (grow_note _ _)).trans (grow_note _ _)

theorem grow_clearRec (i n : Nat) (v : Val) (st : St) : Grow st (clearRec i n v st) := by
  unfold clearRec
  exact (((grow_silent _ _ _).trans (grow_setRec _ _ _ _)).trans (grow_note _ _)).trans (grow_note _ _)

theorem grow_peek (cfg : Cfg) (md : Mode) (i n s : Nat) (st : St) : Grow st (peek cfg md i n s st).2.2 := by
  have k := ((grow_newSub st i n s true).trans (grow_note (.peek st.nsub s) _)).trans (grow_subscribeTo cfg md st.nsub _)
  unfold peek
  dsimp only
  split <;> rename_i e1 <;> rw [e1] at k
  · exact k
  · rename_i st1
    have k2 := grow_callUnsub cfg md st.nsub st1
    split <;> rename_i e2 <;> rw [e2] at k2 <;> exact k.trans k2

theorem grow_reopen (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (ds : List Dep) (st : St) :
    Grow st (reopen cfg md i n v ds st).2.2 := by
  unfold reopen
  split
  · split <;> exact grow_clearRec _ _ _ _
  · rename_i s _
    have k := (grow_openRec cfg i n s st).trans (grow_subscribeTo cfg md st.nsub _)
    dsimp only
    split <;> rename_i e1 <;> rw [e1] at k
    · exact k
    · exact k.trans (grow_same rfl rfl (Nat.le_refl _) rfl)

theorem grow_storeGet (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (st : St) : Grow st (storeGet cfg md i n v st).2.2 := by
  unfold storeGet
  dsimp only
  split
  · exact Grow.refl _
  · have t := grow_touch i n st
    split
    · split
      · exact t
      · split
        · exact t.trans (grow_peek _ _ _ _ _ _)
        · exact t
    · split
      · exact t.trans (grow_note _ _)
      · have k := (t.trans (grow_note (.change i n v) _)).trans (grow_release cfg md i n _)
        split <;> rename_i e1 <;> rw [e1] at k
        · exact k
        · exact k.trans (grow_reopen _ _ _ _ _ _ _)

theorem grow_callSet (cfg : Cfg) (md : Mode) (s : Nat) (v : Val) (st : St) : Grow st (callSet cfg md s v st).2.2 := by
  unfold callSet
  split
  · exact (grow_note _ _).trans (sexec_frame _ _ _ _ _ _).grow
  · exact Grow.refl _

theorem grow_assignName (cfg : Cfg) (md : Mode) (i n k : Nat) (v : Val) (st : St) :
    Grow st (assignName cfg md i n k v st).2.2 := by
  have g := (setSrc_frame md st (.sig k) v).grow
  unfold assignName
  split <;> rename_i e0 <;> rw [e0] at g
  · exact g
  · split
    · have k := (g.trans (grow_note (.assign i n v) _)).trans (grow_release cfg md i n _)
      split <;> rename_i e1 <;> rw [e1] at k
      · exact k
      · unfold dropRec
        exact ((k.trans (grow_silent _ _ _)).trans (grow_setRec _ _ _ _)).trans (grow_note _ _)
    · exact g

theorem grow_releaseAll (cfg : Cfg) (i : Nat) (ns : List Nat) : ∀ st, Grow st (releaseAll cfg i ns st) := by
  induction ns with
  | nil => intro st; exact Grow.refl _
  | cons n ns ih =>
    intro st
    unfold releaseAll
    dsimp only
    split
    · exact (grow_release _ _ _ _ _).trans (ih _)
    · exact ((grow_release _ _ _ _ _).trans (grow_note _ _)).trans (ih _)

theorem grow_close (cfg : Cfg) (i : Nat) (st : St) : Grow st (close cfg i st) := by
  unfold close
  split
  · exact Grow.refl _
  · refine (((grow_note (.destroy i) st).trans (grow_releaseAll cfg i (st.keys i).reverse _)).trans ?_).trans (grow_note _ _)
    refine ⟨⟨[], rfl⟩, fun _ => Nat.le_refl _, Nat.le_refl _, fun j hj => ?_⟩
    simp only [upd]; split
    · rfl
    · exact hj

/-! ## Steps -/

/-- The operation `a` occurs in the code. -/
inductive Occurs (a : Act) : Code → Prop where
  | here (k : Res → Code) : Occurs a (.act a k)
  | later (b : Act) (k : Res → Code) (r : Res) : Occurs a (k r) → Occurs a (.act b k)

/-- The operation `a` occurs in code that has run, as the log says: in one of the handlers and
    scripts `C`, in a derived that has been evaluated, or in an effect, or the teardown function of
    an effect, that has run. -/
inductive Origin (cfg : Cfg) (C : List Code) (log : List Ev) (a : Act) : Prop where
  | code (c : Code) : c ∈ C → Occurs a c → Origin cfg C log a
  | der (d : Nat) : .evalD d ∈ log → Occurs a (cfg.der d) → Origin cfg C log a
  | eff (e : Nat) : .runE e ∈ log → Occurs a (cfg.eff e) → Origin cfg C log a
  | tear (e : Nat) (c : Code) : .tear e ∈ log → cfg.tear e = some c → Occurs a c → Origin cfg C log a
  | life (e : Nat) (v : Val) (c : Code) : .runE e ∈ log → .code c ∈ cfg.life e v → Occurs a c → Origin cfg C log a

theorem Origin.mono {cfg : Cfg} {C : List Code} {l l' : List Ev} (h : ∀ e ∈ l, e ∈ l') {a : Act}
    (o : Origin cfg C l a) : Origin cfg C l' a := by
  cases o with
  | code c h1 h2 => exact .code c h1 h2
  | der d h1 h2 => exact .der d (h _ h1) h2
  | eff e h1 h2 => exact .eff e (h _ h1) h2
  | tear e c h1 h2 h3 => exact .tear e c (h _ h1) h2 h3
  | life e v c h1 h2 h3 => exact .life e v c (h _ h1) h2 h3

/-- The events that only record that something runs. -/
def Ev.plain : Ev → Bool
  | .evalD _ => true
  | .runE _ => true
  | .tear _ => true
  | .say _ => true
  | .threw _ => true
  | _ => false

/-- The steps of the model from the state `a`. -/
inductive Steps (cfg : Cfg) (C : List Code) (a : St) : St → Prop where
  | refl : Steps cfg C a a
  | note (st : St) (e : Ev) : e.plain = true → Steps cfg C a st → Steps cfg C a (note e st)
  | sig (st : St) (md : Mode) (i : Nat) (v : Val) : Steps cfg C a st → Steps cfg C a (setSrc md st (.sig i) v).2
  | storeGet (st : St) (md : Mode) (i n : Nat) (v : Val) :
      Origin cfg C st.log (.store i n v) → Steps cfg C a st → Steps cfg C a (storeGet cfg md i n v st).2.2
  | callSet (st : St) (md : Mode) (s : Nat) (v : Val) : Steps cfg C a st → Steps cfg C a (callSet cfg md s v st).2.2
  | assign (st : St) (md : Mode) (i n k : Nat) (v : Val) :
      Steps cfg C a st → Steps cfg C a (assignName cfg md i n k v st).2.2
  | commit (st st' : St) (d : Nat) (r : Res) (ds : List Dep) : Steps cfg C a st → Steps cfg C a st' →
      Grow (Pkg03Scoping05.note (.evalD d) st) st' → Steps cfg C a (commit st' d r ds)
  | mount (st : St) (e : Nat) : (st.eff e).alive = false → Steps cfg C a st →
      Steps cfg C a (Pkg03Scoping05.note (.mount e) (setEff st e ⟨true, true, false, []⟩))
  | stop (st : St) (e : Nat) : (st.eff e).alive = true → Steps cfg C a st →
      Steps cfg C a (Pkg03Scoping05.note (.stop e) (setEff st e { st.eff e with alive := false }))
  | disarm (st : St) (e : Nat) : Steps cfg C a st → Steps cfg C a (setEff st e { st.eff e with armed := false })
  | ran (st st' : St) (e : Nat) (ds : List Dep) : Steps cfg C a st → Steps cfg C a st' →
      Grow (Pkg03Scoping05.note (.runE e) st) st' →
      Steps cfg C a (setEff st' e { st'.eff e with sched := false, armed := true, deps := ds })
  | begin (st : St) (p v : List (Src × Val)) (f : Bool) : Steps cfg C a st →
      Steps cfg C a { st with view := v, prev := p, flushing := f }
  | close (st : St) (i : Nat) : Steps cfg C a st → Steps cfg C a (close cfg i st)

variable {cfg : Cfg} {C : List Code}

theorem Steps.trans {a b c : St} (h : Steps cfg C a b) (k : Steps cfg C b c) : Steps cfg C a c := by
  induction k with
  | refl => exact h
  | note st e he _ ih => exact .note st e he ih
  | sig st md i v _ ih => exact .sig st md i v ih
  | storeGet st md i n v ho _ ih => exact .storeGet st md i n v ho ih
  | callSet st md s v _ ih => exact .callSet st md s v ih
  | assign st md i n k v _ ih => exact .assign st md i n k v ih
  | commit st st' d r ds _ _ hg ih ih' => exact .commit st st' d r ds ih ih' hg
  | mount st e he _ ih => exact .mount st e he ih
  | stop st e he _ ih => exact .stop st e he ih
  | disarm st e _ ih => exact .disarm st e ih
  | ran st st' e ds _ _ hg ih ih' => exact .ran st st' e ds ih ih' hg
  | begin st p v f _ ih => exact .begin st p v f ih
  | close st i _ ih => exact .close st i ih

theorem Steps.grow {a b : St} (h : Steps cfg C a b) : Grow a b := by
  induction h with
  | refl => exact Grow.refl _
  | note st e he _ ih => exact ih.trans (grow_note _ _)
  | sig st md i v _ ih => exact ih.trans (setSrc_frame _ _ _ _).grow
  | storeGet st md i n v ho _ ih => exact ih.trans (grow_storeGet _ _ _ _ _ _)
  | callSet st md s v _ ih => exact ih.trans (grow_callSet _ _ _ _ _)
  | assign st md i n k v _ ih => exact ih.trans (grow_assignName _ _ _ _ _ _ _)
  | commit st st' d r ds _ _ hg ih ih' =>
    refine ih'.trans ?_
    unfold Pkg03Scoping05.commit
    dsimp only
    split <;> exact grow_same rfl rfl (Nat.le_refl _) rfl
  | mount st e he _ ih => exact (ih.trans (grow_setEff _ _ _)).trans (grow_note _ _)
  | stop st e he _ ih => exact (ih.trans (grow_setEff _ _ _)).trans (grow_note _ _)
  | disarm st e _ ih => exact ih.trans (grow_same rfl rfl (Nat.le_refl _) rfl)
  | ran st st' e ds _ _ hg ih ih' => exact ih'.trans (grow_same rfl rfl (Nat.le_refl _) rfl)
  | begin st p v f _ ih => exact ih.trans (grow_same rfl rfl (Nat.le_refl _) rfl)
  | close st i _ ih => exact ih.trans (grow_close _ _ _)

/-! ## The model is made of steps -/

/-- Every operation of the code has run code as its origin. -/
def Allowed (cfg : Cfg) (C : List Code) (st : St) (c : Code) : Prop := ∀ a, Occurs a c → Origin cfg C st.log a

theorem Allowed.mono {a b : St} {c : Code} (g : Grow a b) (h : Allowed cfg C a c) : Allowed cfg C b c :=
  fun x hx => (h x hx).mono fun _ he => g.mem he

theorem steps_doAct {rd : Mode → Nat → St → Res × List Dep × St} (hrd : ∀ md d st, Steps cfg C st (rd md d st).2.2)
    (md : Mode) (a : Act) (st : St) (h : Origin cfg C st.log a) : Steps cfg C st (doAct cfg rd md a st).2.2 := by
  cases a with
  | sig i => exact .refl
  | put i v => exact .sig _ _ _ _ .refl
  | der d => exact hrd _ _ _
  | store i n v => exact .storeGet _ _ _ _ _ h .refl
  | set s v => exact .callSet _ _ _ _ .refl
  | assign i n k v => exact .assign _ _ _ _ _ _ .refl
  | say v => exact .note _ _ rfl .refl

theorem steps_exec {rd : Mode → Nat → St → Res × List Dep × St} (hrd : ∀ md d st, Steps cfg C st (rd md d st).2.2)
    (md : Mode) (c : Code) : ∀ st, Allowed cfg C st c → Steps cfg C st (exec cfg rd md c st).2.2 := by
  induction c with
  | ret v => intro st _; exact .refl
  | throw v => intro st _; exact .refl
  | act a k ih =>
    intro st h
    have s1 := steps_doAct hrd md a st (h a (.here k))
    exact s1.trans (ih _ _ ((show Allowed cfg C st (k (doAct cfg rd md a st).1) from
      fun x hx => h x (.later _ _ _ hx)).mono s1.grow))

theorem steps_depsOk {rf : Nat → St → St} (h : ∀ j st, Steps cfg C st (rf j st)) (ds : List Dep) :
    ∀ st, Steps cfg C st (depsOk rf ds st).2 := by
  induction ds with
  | nil => intro st; exact .refl
  | cons d ds ih =>
    intro st
    unfold depsOk
    split
    · split
      · exact ih _
      · exact .refl
    · dsimp only
      split
      · exact (h _ _).trans (ih _)
      · exact h _ _

theorem steps_readDer (b : Nat) : ∀ md d st, Steps cfg C st (readDer cfg b md d st).2.2 := by
  induction b with
  | zero => intro md d st; exact .refl
  | succ b ih =>
    intro md d st
    have ev : ∀ md st, Steps cfg C st (exec cfg (readDer cfg b) md (cfg.der b) (note (.evalD b) st)).2.2 := by
      intro md st
      exact (Steps.note st (.evalD b) rfl .refl).trans
        (steps_exec ih md _ _ fun x hx => .der b (by simp [note]) hx)
    unfold readDer
    split
    · split
      · exact ev _ _
      · dsimp only
        have hc : Steps cfg C st (if (st.der b).ran then depsOk (fun j st => (readDer cfg b .handler j st).2.2) (st.der b).deps st else (false, st)).2 := by
          split
          · exact steps_depsOk (fun j st => ih _ _ _) _ _
          · exact .refl
        revert hc
        generalize (if (st.der b).ran then depsOk (fun j st => (readDer cfg b .handler j st).2.2) (st.der b).deps st else (false, st)) = c
        intro hc
        split
        · exact hc
        · have g : Grow (note (.evalD b) c.2) (exec cfg (readDer cfg b) .derived (cfg.der b) (note (.evalD b) c.2)).2.2 :=
            (steps_exec (C := C) ih .derived (cfg.der b) _ fun x hx => .der b (by simp [note]) hx).grow
          exact hc.trans (.commit c.2 _ _ _ _ .refl (ev _ _) g)
    · exact ih _ _ _

theorem steps_execAll (md : Mode) (c : Code) (st : St) (h : Allowed cfg C st c) :
    Steps cfg C st (execAll cfg md c st).2.2 := steps_exec (steps_readDer _) md c st h

theorem steps_noteErr (r : Res) (st : St) : Steps cfg C st (noteErr r st) := by
  unfold noteErr; split
  · exact .refl
  · exact .note _ _ rfl .refl

theorem steps_runTear (e : Nat) (st : St) : Steps cfg C st (runTear cfg e st) := by
  unfold runTear
  split
  · dsimp only
    split
    · exact .disarm _ _ .refl
    · rename_i c hc
      refine (((Steps.disarm st e .refl).trans (.note _ (.tear e) rfl .refl)).trans (steps_execAll _ c _ ?_)).trans
        (steps_noteErr _ _)
      exact fun x hx => .tear e c (by simp [note]) hc hx
  · exact .refl

/-- The code of a creation or destruction has run code as its origin. -/
def LifeOk (cfg : Cfg) (C : List Code) (st : St) (l : Life) : Prop :=
  ∀ c, l = .code c → Allowed cfg C st c

theorem steps_doLife (l : Life) (st : St) (h : LifeOk cfg C st l) : Steps cfg C st (doLife cfg st l) := by
  cases l with
  | mount e =>
    show Steps cfg C st (if (st.eff e).alive then st else _)
    split
    · exact .refl
    · rename_i ha; exact .mount _ _ (by simp [ha]) .refl
  | stop e =>
    show Steps cfg C st (if (st.eff e).alive then _ else st)
    split
    · rename_i ha; exact (Steps.stop st e ha .refl).trans (steps_runTear _ _)
    · exact .refl
  | close i => exact .close _ _ .refl
  | code c => exact (steps_execAll _ c _ (h c rfl)).trans (steps_noteErr _ _)

theorem steps_lives (ls : List Life) : ∀ st, (∀ l ∈ ls, LifeOk cfg C st l) → Steps cfg C st (ls.foldl (doLife cfg) st) := by
  induction ls with
  | nil => intro st _; exact .refl
  | cons l ls ih =>
    intro st h
    have s1 := steps_doLife l st (h l (by simp))
    exact s1.trans (ih _ fun l' hl' c hc => (h l' (by simp [hl']) c hc).mono s1.grow)

theorem steps_runEff (e : Nat) (st : St) : Steps cfg C st (runEff cfg e st) := by
  unfold runEff
  dsimp only
  have s0 : Steps cfg C st (runTear cfg e st) := steps_runTear e st
  revert s0
  generalize runTear cfg e st = st0
  intro s0
  have s1 : Steps cfg C (note (.runE e) st0) (execAll cfg .effect (cfg.eff e) (note (.runE e) st0)).2.2 :=
    steps_execAll _ _ _ fun x hx => .eff e (by simp [note]) hx
  have g1 := s1.grow
  have s2 : Steps cfg C st (execAll cfg .effect (cfg.eff e) (note (.runE e) st0)).2.2 :=
    (s0.trans (.note _ (.runE e) rfl .refl)).trans s1
  revert s2 g1
  generalize execAll cfg .effect (cfg.eff e) (note (.runE e) st0) = r
  intro g1 s2
  have s3 := Steps.ran st0 r.2.2 e r.2.1 s0 s2 g1
  split
  · refine s3.trans (steps_lives _ _ fun l hl c hc => ?_)
    subst hc
    exact fun x hx => .life e _ c (g1.mem (by simp [note])) hl hx
  · exact .note _ _ rfl (.disarm _ _ s3)

theorem steps_visit (st : St) (e : Nat) : Steps cfg C st (visit cfg st e) := by
  unfold visit
  split
  · split
    · exact steps_runEff _ _
    · dsimp only
      have h := steps_depsOk (C := C) (cfg := cfg) (rf := fun j st => (readDer cfg cfg.nDer .handler j st).2.2)
        (fun j st => steps_readDer _ _ _ _) (st.eff e).deps st
      split
      · exact h
      · exact h.trans (steps_runEff _ _)
  · exact .refl

theorem steps_visits (es : List Nat) : ∀ st, Steps cfg C st (es.foldl (visit cfg) st) := by
  induction es with
  | nil => intro st; exact .refl
  | cons e es ih => intro st; exact (steps_visit _ _).trans (ih _)

theorem steps_batch (st : St) : Steps cfg C st (batch cfg st) :=
  (Steps.begin st [] st.prev true .refl).trans (steps_visits _ _)

theorem steps_rounds (k : Nat) : ∀ st, Steps cfg C st (rounds cfg k st) := by
  induction k with
  | zero => intro st; exact .refl
  | succ k ih =>
    intro st
    unfold rounds
    dsimp only
    split
    · exact steps_batch _
    · exact (steps_batch _).trans (ih _)

theorem steps_flush (st : St) : Steps cfg C st (flush cfg st) :=
  (steps_rounds cfg.limit st).trans (.begin _ (rounds cfg cfg.limit st).prev _ _ .refl)

/-- The code of the handlers and scripts of a program. -/
def codesOf : List Op → List Code
  | [] => []
  | .code c :: ops => c :: codesOf ops
  | .life (.code c) :: ops => c :: codesOf ops
  | _ :: ops => codesOf ops

theorem steps_ops (ops : List Op) : ∀ st, (∀ c ∈ codesOf ops, c ∈ C) → Steps cfg C st (runOps cfg ops st) := by
  induction ops with
  | nil => intro st _; exact .refl
  | cons o ops ih =>
    intro st h
    have s1 : Steps cfg C st (doOp cfg st o) := by
      cases o with
      | code c => exact steps_doLife (.code c) _ fun c' hc' x hx => .code c (h c (by simp [codesOf])) (by injection hc' with hc'; subst hc'; exact hx)
      | flush => exact steps_flush _
      | life l =>
        refine steps_doLife _ _ fun c' hc' x hx => ?_
        subst hc'
        exact .code c' (h c' (by simp [codesOf])) hx
    refine s1.trans (ih _ fun c hc => h c ?_)
    cases o with
    | code c' => simp [codesOf, hc]
    | flush => simpa [codesOf] using hc
    | life l => cases l <;> simp [codesOf, hc]

/-- Every run of a program is made of steps. -/
theorem steps_runOps (ops : List Op) (st : St) : Steps cfg (codesOf ops) st (runOps cfg ops st) :=
  steps_ops ops st fun _ h => h

/-- The states at the points of the runs of programs: those that steps reach from a start. The code of
    a component evaluates a store subscription only at such a point (`steps_exec`, `steps_runOps`). -/
def Reach (cfg : Cfg) (st : St) : Prop := ∃ C sig cur, Steps cfg C (init sig cur) st

theorem reach_runOps (cfg : Cfg) (ops : List Op) (sig cur : Nat → Val) : Reach cfg (runOps cfg ops (init sig cur)) :=
  ⟨_, _, _, steps_runOps ops _⟩

end Pkg03Scoping05
end SvelteStdlib
