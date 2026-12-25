/-
  Annex D.1, package 06-props-05: the dependencies of a derived are the signals that its last evaluation read, in every state of
  every history (`Src`, `hist_src`), and what this says about the [[Local]] of a prop:

  * `getter_dep`: every signal that the getter of the props object read in the last evaluation of [[Local]] is one of its
    dependencies;
  * `dep_getter`: there is no other one, except FallbackDerived, when the getter gave `undefined`;
  * `hist_cuts`: no abort signal makes a [[Local]] dirty, since PropValue requests none.

  Clause references: sec-commitdependencies, sec-updatederived, sec-assignderived, sec-propvalue, sec-initializeprop.
-/
import SvelteReactivity.Pkg06Props05

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props05

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02 SvelteReactivity.Pkg06Props04

variable {P : Type} [DecidableEq P] {g : Graph P} {n0 : Nat} {D : Nat → Bool} {u : P} {R : Ref P}

/-- Every evaluated derived has the dependencies that a call of its function recorded, and requested an abort signal only if that call
  did (sec-commitdependencies). -/
def Src (g : Graph P) (st : St P) : Prop :=
  ∀ j, st.d.dval j ≠ none → ∃ s, st.d.deps j = (call g.N (upBelow g j) j (g.decl j) s).run.acc ∧
    (st.d.req j = true → (call g.N (upBelow g j) j (g.decl j) s).run.rq = true)

/-- A step that keeps `Src` and aborts no signal. -/
structure Keep (g : Graph P) (a b : St P) : Prop where
  src : Src g a → Src g b
  cuts : b.cuts = a.cuts

theorem Keep.refl (a : St P) : Keep g a a := ⟨id, rfl⟩

theorem Keep.trans {a b c : St P} (h1 : Keep g a b) (h2 : Keep g b c) : Keep g a c := ⟨fun h => h2.src (h1.src h), h2.cuts.trans h1.cuts⟩

/-- A step that changes no dependency and evaluates nothing. -/
theorem Keep.of {a b : St P} (h1 : b.d.deps = a.d.deps) (h2 : ∀ j, b.d.dval j ≠ none → a.d.dval j ≠ none) (h3 : b.d.req = a.d.req)
    (h4 : b.cuts = a.cuts) : Keep g a b :=
  ⟨fun h j hj => by rw [h1, h3]; exact h j (h2 j hj), h4⟩

theorem keep_rd (st : St P) (rd : Nat → Nat) : Keep g st { st with rd := rd } := .of rfl (fun _ h => h) rfl rfl

theorem keep_asn (st : St P) (asn : Nat → Nat) : Keep g st { st with asn := asn } := .of rfl (fun _ h => h) rfl rfl

/-- UpdateDerived keeps the property. -/
def KOK (g : Graph P) (up : Nat → St P → St P) (j : Nat) : Prop := ∀ st, Inv g.N st → (0 < st.rd j ∨ 0 < st.asn j) → Keep g st (up j st)

theorem proxify_keep (v : JV P) (st : St P) (r : Run P) : Keep g st (proxify v st r).1 := by
  unfold proxify; split
  · split
    · exact .of rfl (fun _ h => h) rfl rfl
    · exact .refl _
  · exact .refl _

theorem setS_req (N : Ora P) (i : Nat) (v : JV P) (d : XM.DS (JV P) (JV P) Unit) :
    (XM.setS (store N) i v d).deps = d.deps ∧ (XM.setS (store N) i v d).dval = d.dval ∧ (XM.setS (store N) i v d).req = d.req := by
  unfold XM.setS; split <;> exact ⟨rfl, rfl, rfl⟩

theorem writeSrc_keep (N : Ora P) (m : Mode) (i : Nat) (v : JV P) (st : St P) : Keep g st (writeSrc N m i v st) := by
  unfold writeSrc; split
  · exact .of rfl (fun _ h => h) rfl rfl
  · obtain ⟨a, b, c⟩ := setS_req N i v st.d
    exact .of a (fun j h => by rw [show ({ st with d := XM.setS (store N) i v st.d } : St P).d.dval = st.d.dval from b] at h; exact h) c rfl

section steps
variable {up : Nat → St P → St P} {m : Mode} {n : Nat}

theorem readSig_keep (hk : ∀ j, m.below j = true → KOK g up j) {st : St P} {r : Run P} (hp : Pre g.N m n st r) (t : Bool) (s : Sig) :
    Keep g st (readSig up m t s st r).st := by
  unfold Pkg05DerivedEffects02.readSig
  cases s with
  | src i => exact .refl _
  | der j =>
    dsimp only
    split
    · exact .of rfl (fun _ h => h) rfl rfl
    split
    · exact .of rfl (fun _ h => h) rfl rfl
    rename_i hb
    have hq : Quiet n st { st with rd := fset st.rd j (st.rd j + 1) } :=
      { Quiet.refl n st with rd := fun i => by simp only [fset]; split <;> simp_all }
    exact (keep_rd st (fset st.rd j (st.rd j + 1))).trans (hk j (by simpa using hb) _ (hq.inv hp.inv) (.inl (by simp)))

theorem assignD_keep (hup : ∀ j, m.below j = true → UpOK g.N up j) (hk : ∀ j, m.below j = true → KOK g up j) {st : St P} {r : Run P} (hp : Pre g.N m n st r) (d : Nat) (v : JV P) :
    Keep g st (assignD g.N up m d v st r).st := by
  unfold assignD
  split
  · exact .of rfl (fun _ h => h) rfl rfl
  rename_i hm
  split
  · exact .of rfl (fun _ h => h) rfl rfl
  have hb : m.below d = true := by cases m <;> simp_all [Mode.isDer, Mode.below]
  have hi := (asn_grows g.N st d hp.inv).2
  have hr : 0 < fset st.asn d (st.asn d + 1) d := by simp
  have h1 := hk d hb _ hi (.inr hr)
  have hf := (hup d hb _ hi (.inr hr)).2.2
  refine (keep_asn st (fset st.asn d (st.asn d + 1))).trans (h1.trans ?_)
  dsimp only
  generalize up d { st with asn := fset st.asn d (st.asn d + 1) } = s at hf
  rcases assignStep_cases g.N s.d d v with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact .refl _
  · rw [h]
    refine .of rfl (fun j hj => ?_) rfl rfl
    by_cases hjd : j = d
    · subst hjd
      rw [XM.fresh_der] at hf
      exact Option.isSome_iff_ne_none.mp hf.1
    · simpa [XM.ovr, fset, hjd] using hj

theorem step_keep (hup : ∀ j, m.below j = true → UpOK g.N up j) (hk : ∀ j, m.below j = true → KOK g up j) {st : St P} {r : Run P}
    (hp : Pre g.N m n st r) (a : Act P) : Keep g st (step g.N up m a st r).st := by
  have hw : ∀ i v, Keep g st (writeSrc g.N m i (proxify v st r).2.1 (proxify v st r).1) := fun i v =>
    (proxify_keep v st r).trans (writeSrc_keep ..)
  have he : ∀ k (st : St P) (r : Run P), Keep g st (throwErr k st r).st := fun k st r => .of rfl (fun _ h => h) rfl rfl
  unfold Pkg05DerivedEffects02.step
  cases a with
  | get t s => exact readSig_keep hk hp t s
  | prop o key =>
    dsimp only
    split
    · split
      · exact .refl _
      · split
        · exact readSig_keep hk hp true _
        · exact .refl _
      · exact .refl _
    · exact he ..
    · exact .refl _
  | setProp o key v =>
    dsimp only
    split
    · split
      · exact .of rfl (fun _ h => h) rfl rfl
      · split
        · exact he ..
        · split
          · exact hw _ v
          · exact .refl _
      · exact .refl _
    · exact he ..
    · exact .refl _
  | set i v =>
    dsimp only
    split
    · exact he ..
    · exact hw i v
  | assign j v => exact assignD_keep hup hk hp j v
  | update j pre inc =>
    dsimp only
    have h1 := readSig_ok hup hp true (.der j)
    have h2 := readSig_keep hk hp true (.der j)
    generalize Pkg05DerivedEffects02.readSig up m true (.der j) st r = o at h1 h2
    split
    · exact h2
    · split
      · exact h2.trans (he ..)
      · exact h2.trans (assignD_keep hup hk (h1.pre hp) j _)
  | obj ps => exact .of rfl (fun _ h => h) rfl rfl
  | state v => exact proxify_keep v st r
  | signal => exact .refl _

theorem exec_keep (hup : ∀ j, m.below j = true → UpOK g.N up j) (hk : ∀ j, m.below j = true → KOK g up j) :
    ∀ (c : Code P) (st : St P) (r : Run P), Pre g.N m n st r → Keep g st (exec g.N up m c st r).st
  | .ret _, _, _, _ => .refl _
  | .throw _, _, _, _ => .refl _
  | .act a k, st, r, hp =>
    (step_keep hup hk hp a).trans (exec_keep hup hk (k (Pkg05DerivedEffects02.step g.N up m a st r).res) _ _ ((step_ok hup hp a).pre hp))
  | .var v k, st, r, hp =>
    Keep.trans (b := (newVar v st r).1) ((proxify_keep v st r).trans (.of rfl (fun _ h => h) rfl rfl))
      (exec_keep hup hk (k (newVar v st r).2.1) _ _ ((newVar_post hp v).pre hp))

theorem checkDeps_keep : ∀ (l : List (Dep (Cmp P))) (st : St P), Inv g.N st →
    (∀ e ∈ l, ∀ m, e.sig = .der m → 0 < st.rd m ∧ UpOK g.N up m ∧ KOK g up m) → Keep g st (checkDeps up l st).2
  | [], _, _, _ => .refl _
  | e :: rest, st, hi, hl => by
    have h1 : Grows st (bring up e.sig st) ∧ Inv g.N (bring up e.sig st) ∧ Keep g st (bring up e.sig st) := by
      cases hs : e.sig with
      | src i => exact ⟨Grows.refl st, hi, .refl _⟩
      | der j =>
        obtain ⟨hr, h1, h2⟩ := hl e (List.mem_cons_self ..) j hs
        exact ⟨(h1 st hi (.inl hr)).1.toGrows, (h1 st hi (.inl hr)).2.1, h2 st hi (.inl hr)⟩
    unfold Pkg05DerivedEffects02.checkDeps
    generalize bring up e.sig st = st1 at h1
    obtain ⟨a, b, c⟩ := h1
    dsimp only
    split
    · exact c.trans (checkDeps_keep rest st1 b (fun e' he' m hm => by
        obtain ⟨x, y⟩ := hl e' (List.mem_cons_of_mem _ he') m hm
        exact ⟨Nat.lt_of_lt_of_le x (a.rd m), y⟩))
    · exact c

end steps

theorem upd_keep (g : Graph P) (k : Nat) : KOK g (upd g) k := by
  intro st hi hr
  rw [upd_eq]
  have hup : ∀ j, j < k → UpOK g.N (upBelow g k) j := fun j hj => upBelow_ok g hj
  have hk : ∀ j, j < k → KOK g (upBelow g k) j := by
    intro j hj st' hi' hr'
    simp only [upBelow, hj, ite_true]; exact upd_keep g j st' hi' hr'
  have hdep : ∀ e ∈ st.d.deps k, ∀ m, e.sig = .der m → 0 < st.rd m ∧ UpOK g.N (upBelow g k) m ∧ KOK g (upBelow g k) m :=
    fun e he m hm => ⟨hi.seen k e he m hm, hup m (hi.below k e he m hm), hk m (hi.below k e he m hm)⟩
  show Keep g st (updStep g (upBelow g k) k st)
  have hq : let q := (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps (upBelow g k) (st.d.deps k) st)
      Inv g.N q.2 ∧ Keep g st q.2 := by
    dsimp only
    split
    · exact ⟨hi, .refl _⟩
    · refine ⟨?_, checkDeps_keep _ _ hi hdep⟩
      exact (checkDeps_ok (N := g.N) k st.nsrc (st.d.deps k) st hi (Nat.le_refl _)
        (fun e he m hm => ⟨hi.below k e he m hm, (hdep e he m hm).1, (hdep e he m hm).2.1⟩)).2.1
  unfold Pkg05DerivedEffects02.updStep
  generalize (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps (upBelow g k) (st.d.deps k) st) = q at hq
  obtain ⟨h1, h2⟩ := hq
  dsimp only
  split
  · refine h2.trans ?_
    have hx : ∀ c : Code P, Keep g q.2 (exec g.N (upBelow g k) (.derived k) c q.2 {}).st := fun c =>
      exec_keep (n := q.2.nsrc) (fun j h => hup j (below_lt h)) (fun j h => hk j (below_lt h)) c q.2 {} (Pre.start _ h1 (Nat.le_refl _))
    have hcall : Keep g q.2 (call g.N (upBelow g k) k (g.decl k) q.2).st := by
      unfold Pkg05DerivedEffects02.call
      cases g.decl k with
      | expr c => exact hx c
      | byFn c => exact hx c
      | byVal v => exact .of rfl (fun _ h => h) rfl rfl
    refine ⟨fun hs j hj => ?_, hcall.cuts⟩
    by_cases hjk : j = k
    · subst hjk
      refine ⟨q.2, ?_, fun hq => ?_⟩
      · unfold Pkg05DerivedEffects02.commit; dsimp only; split <;> simp
      · unfold Pkg05DerivedEffects02.commit at hq; dsimp only at hq; split at hq <;> simpa using hq
    · have := hcall.src hs j (by
        intro h; apply hj
        unfold Pkg05DerivedEffects02.commit; dsimp only; split <;> simp [fset, hjk, h])
      obtain ⟨s, a, b⟩ := this
      refine ⟨s, ?_, fun hq => b ?_⟩
      · rw [← a]; unfold Pkg05DerivedEffects02.commit; dsimp only; split <;> simp [fset, hjk]
      · unfold Pkg05DerivedEffects02.commit at hq; dsimp only at hq; split at hq <;> simpa [fset, hjk] using hq
  · exact h2
termination_by k

/-- A program run by an event handler, an effect or the instance script, at any point of its run. -/
theorem prog_keep (g : Graph P) {m : Mode} {n : Nat} (c : Code P) {st : St P} {r : Run P} (hp : Pre g.N m n st r) :
    Keep g st (exec g.N (upd g) m c st r).st :=
  exec_keep (fun j _ => upd_ok g j) (fun j _ => upd_keep g j) c st r hp

theorem visit_keep (g : Graph P) {w : W P} (hw : WInv g.N w) (e : Nat) : Keep g w.st (visit g w e).st := by
  have hq : let q := (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st))
      Inv g.N q.2 ∧ Keep g w.st q.2 := by
    dsimp only
    split
    · obtain ⟨_, b, _⟩ := checkAll_ok g w.st hw.st (w.edeps e) (hw.recs e)
      exact ⟨b, checkDeps_keep _ _ hw.st (fun dp hd m hm => ⟨(hw.recs e dp hd).2 m hm, upd_ok g m, upd_keep g m⟩)⟩
    · exact ⟨hw.st, .refl _⟩
  unfold Pkg05DerivedEffects02.visit
  generalize (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st)) = q at hq
  dsimp only at hq ⊢
  split
  · exact hq.2.trans (prog_keep g (n := 0) (g.eff e) (Pre.start .effect hq.1 (Nat.zero_le _)))
  · exact hq.2

theorem visits_keep (g : Graph P) : ∀ (l : List Nat) {w : W P}, WInv g.N w → Keep g w.st (l.foldl (visit g) w).st
  | [], _, _ => .refl _
  | e :: l, _, hw => (visit_keep g hw e).trans (visits_keep g l (visit_ok g hw e).1)

theorem flush_keep (g : Graph P) : ∀ (n : Nat) {w : W P}, WInv g.N w → Keep g w.st (flush g n w).st
  | 0, _, _ => .refl _
  | n + 1, w, hw => by
    have h1 := visits_keep g (List.range g.nEff) hw
    unfold Pkg05DerivedEffects02.flush Pkg05DerivedEffects02.round
    dsimp only
    split
    · exact h1
    · exact h1.trans (flush_keep g n (visits_ok g _ hw).1)

theorem init_keep {w : W P} (h : HInv g n0 D w) (R : Ref P) (written : Bool) {m : Mode} :
    Keep g w.st (initProp g.N (upd g) m u R written w.st {}).out.st := by
  have hp0 := Pre.start (N := g.N) m h.inv.st (Nat.le_refl w.st.nsrc)
  refine init_keeps (T := fun s => Keep g w.st s) h.sv.n (fun _ _ h => h.trans (.of rfl (fun _ h => h) rfl rfl))
    (fun k _ r h => h.trans (.of rfl (fun _ h => h) rfl rfl))
    (fun _ _ st r hp hu => hu.trans (prog_keep g _ hp)) (fun _ st r hp hu => hu.trans (prog_keep g _ hp))
    (fun st r hp hu => hu.trans (prog_keep g _ hp))
    (fun st r hp hu _ => ?_) written hp0 h.sv (.refl _)
  have h1 := exec_ok (fun j _ => upd_ok g j) (R.get u) st r hp
  exact (hu.trans (prog_keep g _ hp)).trans (prog_keep g _ (h1.pre hp))

/-- An abort signal of a derived that never requests one is not aborted. -/
def NoSignal (g : Graph P) (d : Nat) : Prop := ∀ s, (call g.N (upBelow g d) d (g.decl d) s).run.rq = false

theorem hop_src {w : W P} (h : HInv g n0 D w) (hs : Src g w.st) (o : HOp P) :
    Src g (o.run g u w).st ∧ ∀ d, NoSignal g d → w.st.d.dval d ≠ none → (o.run g u w).st.cuts d = w.st.cuts d := by
  have key : ∀ {b : St P}, Keep g w.st b → Src g b ∧ ∀ d, NoSignal g d → w.st.d.dval d ≠ none → b.cuts d = w.st.cuts d :=
    fun k => ⟨k.src hs, fun d _ _ => by rw [k.cuts]⟩
  cases o with
  | init R' written => exact key (init_keep h R' written)
  | op o =>
    cases o with
    | declare k => exact key (.of rfl (fun _ h => h) rfl rfl)
    | handler c => exact key (prog_keep g (n := 0) c (Pre.start .none h.inv.st (Nat.zero_le _)))
    | flush n => exact key (flush_keep g n h.inv)
    | disconnect k =>
      show Src g (disconnect k w.st) ∧ ∀ d, NoSignal g d → w.st.d.dval d ≠ none → (disconnect k w.st).cuts d = w.st.cuts d
      unfold Pkg05DerivedEffects02.disconnect
      split
      · rename_i hr
        refine ⟨fun j hj => ?_, fun d hd hv => ?_⟩
        · obtain ⟨s, a, b⟩ := hs j hj
          refine ⟨s, a, fun hq => b ?_⟩
          simp only [fset] at hq; split at hq
          · cases hq
          · exact hq
        · have : d ≠ k := by
            intro e; subst e
            obtain ⟨s, _, b⟩ := hs d hv
            have := b hr; rw [hd s] at this; cases this
          exact fset_ne _ _ this
      · exact ⟨hs, fun _ _ _ => rfl⟩

/-- **The dependencies of every derived are the reads of its last evaluation, in every state of a history**, and the abort signal of a derived
  whose function requests none is never aborted. -/
theorem hist_src (u : P) : ∀ (hs : List (HOp P)) {w : W P}, HInv g n0 D w → Src g w.st →
    Src g (runH g u w hs).st ∧ ∀ d, NoSignal g d → w.st.d.dval d ≠ none → (runH g u w hs).st.cuts d = w.st.cuts d
  | [], _, _, h => ⟨h, fun _ _ _ => rfl⟩
  | o :: hs, w, h, hsrc => by
    obtain ⟨a, b⟩ := hop_src (u := u) h hsrc o
    obtain ⟨h1, h2⟩ := hop_v h u o
    obtain ⟨c, e⟩ := hist_src u hs h1 a
    refine ⟨c, fun d hd hv => (e d hd (fun h0 => ?_)).trans (b d hd hv)⟩
    have h3 : w.st.d.runs d ≠ 0 := fun h3 => hv ((h.inv.st.none_iff d).2 h3)
    have h4 := (h1.inv.st.none_iff d).mp h0
    have := h2.st.runs_le d; omega

/-- A history starts with no evaluated derived. -/
theorem start_src (g : Graph P) (vals : List (JV P)) (D : Nat → Bool) : Src g (start vals D).st :=
  fun _ hj => absurd rfl hj

theorem reach_src {w : W P} (h : Pkg06Props04.Reach g u n0 D w) : Src g w.st := by
  obtain ⟨vals, hs, rfl, rfl⟩ := h
  exact (hist_src u hs (start_hinv g vals D) (start_src g vals D)).1

/-! ### The dependencies of [[Local]] -/

theorem note_rq (m : Mode) (t : Bool) (s : Sig) (st : St P) (r : Run P) : (note m t s st r).rq = r.rq := by
  unfold note; split <;> rfl

theorem pure_rq {k : Nat} (N : Ora P) (up : Nat → St P → St P) (m : Mode) : ∀ {c : Code P}, Pure n0 D k c → ∀ (st : St P) (r : Run P),
    (exec N up m c st r).run.rq = r.rq := by
  intro c hc
  induction hc with
  | ret => intro st r; rfl
  | throw => intro st r; rfl
  | src i f _ _ ih =>
    intro st r
    simp only [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, Pkg05DerivedEffects02.readSig]
    rw [ih, note_rq]
  | der j f _ _ _ ih =>
    intro st r
    simp only [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step]
    rw [ih]
    unfold Pkg05DerivedEffects02.readSig
    dsimp only
    split
    · rfl
    · split
      · rfl
      · exact note_rq ..

/-- [[Local]] requests no abort signal if the getter of the parent only reads signals. -/
theorem local_noSignal (hc : Created g u R) {d : Nat} (hl : R.loc = some d) (hp : Pure n0 D d (R.get u)) (hfd : D R.fd = true) : NoSignal g d := by
  intro s
  rw [(hc.loc d hl).2]
  exact pure_rq g.N _ _ (value_pure hp hfd (hc.loc d hl).1) s {}

theorem treads_andThen (N : Ora P) (up : Nat → St P → St P) (m : Mode) (k : JV P → Code P) : ∀ (c : Code P) (st : St P) (r : Run P),
    treads N up m (c.andThen k) st r = treads N up m c st r ++ match (exec N up m c st r).res with
      | .ok v => treads N up m (k v) (exec N up m c st r).st (exec N up m c st r).run
      | .error _ => []
  | .ret _, _, _ => by simp [Code.andThen, treads, Pkg05DerivedEffects02.exec]
  | .throw _, _, _ => by simp [Code.andThen, treads, Pkg05DerivedEffects02.exec]
  | .act a k', st, r => by
    simp only [Code.andThen, treads, Pkg05DerivedEffects02.exec, treads_andThen N up m k (k' _), List.append_assoc]
  | .var v k', st, r => by
    simp only [Code.andThen, treads, Pkg05DerivedEffects02.exec, treads_andThen N up m k (k' _)]

/-- What the last evaluation of [[Local]] read. -/
theorem local_reads (hc : Created g u R) {st : St P} (hs : Src g st) {d : Nat} (hl : R.loc = some d) (hv : st.d.dval d ≠ none) :
    ∃ s, ∀ x, (∃ e ∈ st.d.deps d, e.sig = x) ↔ x ∈ treads g.N (upBelow g d) (.derived d) (R.value u) s {} := by
  obtain ⟨s, h1, _⟩ := hs d hv
  refine ⟨s, fun x => ?_⟩
  rw [h1, (hc.loc d hl).2]
  have := exec_sigs g.N (upBelow g d) (m := .derived d) (by simp) (R.value u) s {} x
  simp only [List.not_mem_nil, false_and, exists_false, false_or] at this
  exact this

/-- **The signals read by the getter of the props object are dependencies of [[Local]]** (props.reassign.parent-wins), in every state of a history in
  which it was evaluated: `s` is the state of its last evaluation. -/
theorem getter_dep (hc : Created g u R) {st : St P} (hs : Src g st) {d : Nat} (hl : R.loc = some d) (hv : st.d.dval d ≠ none) :
    ∃ s, ∀ x ∈ treads g.N (upBelow g d) (.derived d) (R.get u) s {}, ∃ e ∈ st.d.deps d, e.sig = x := by
  obtain ⟨s, h⟩ := local_reads hc hs hl hv
  refine ⟨s, fun x hx => (h x).2 ?_⟩
  unfold Ref.value
  rw [treads_andThen]
  exact List.mem_append.mpr (.inl hx)

/-- **[[Local]] has no other dependency than the signals that the getter read, except FallbackDerived when the getter gave `undefined`**
  (props.reassign.parent-wins, sec-propvalue). -/
theorem dep_getter (hc : Created g u R) {st : St P} (hs : Src g st) {d : Nat} (hl : R.loc = some d) (hv : st.d.dval d ≠ none) :
    ∃ s, ∀ e ∈ st.d.deps d, e.sig ∈ treads g.N (upBelow g d) (.derived d) (R.get u) s {} ∨
      (e.sig = .der R.fd ∧ R.fallback.isSome = true ∧ (exec g.N (upBelow g d) (.derived d) (R.get u) s {}).res = .ok .undef) := by
  obtain ⟨s, h⟩ := local_reads hc hs hl hv
  refine ⟨s, fun e he => ?_⟩
  have h1 := (h e.sig).1 ⟨e, he, rfl⟩
  unfold Ref.value at h1
  rw [treads_andThen] at h1
  rcases List.mem_append.mp h1 with h1 | h1
  · exact .inl h1
  · right
    split at h1
    · rename_i v hv
      unfold Ref.orFallback at h1
      split at h1
      · rename_i hu
        split at h1
        · rename_i hf
          subst hu
          refine ⟨?_, hf, hv⟩
          simp only [fallbackRead, getC, treads, Act.reads] at h1
          rcases List.mem_append.mp h1 with h2 | h2
          · simp only [Option.mem_toList, Option.mem_def, Option.filter_eq_some_iff] at h2
            simpa using h2.1.symm
          · revert h2
            generalize (Pkg05DerivedEffects02.step g.N (upBelow g d) (.derived d) (.get true (.der R.fd)) _ _).res = x
            cases x <;> simp [Code.done, treads]
        · simp [treads] at h1
      · simp [treads] at h1
    · cases h1

end SvelteReactivity.Pkg06Props05
