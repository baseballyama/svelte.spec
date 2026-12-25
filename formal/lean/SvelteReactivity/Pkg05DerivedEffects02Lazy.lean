/-
  Annex D.1, package 05-derived-effects-02: the theorems of `derived.lazy`, `derived.equality` and
  `derived.not-callable` on the machine of `Pkg05DerivedEffects02Machine.lean`.

  Clause references: sec-initializederiveddeclarator, sec-derived-runtime-client, sec-evaluatederived,
  sec-setderivedvalue, sec-isdirty, sec-strictequals, sec-updatereaction.
-/
import SvelteReactivity.Pkg05DerivedEffects02Reqs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects02

open SvelteReactivity SvelteReactivity.Values

variable {P : Type} [DecidableEq P]

/-! ### derived.lazy -/

/-- **Creating a derived does not call its function** (derived.lazy), and completes normally for every
  initializer, a value that is not callable included (derived.not-callable): no derived is evaluated, and
  nothing of the store changes. -/
theorem declare_lazy (g : Graph P) (w : W P) (d : Nat) :
    ((Op.declare d).run g w).2 = .ok .undef ∧ ((Op.declare d).run g w).1.st.d = w.st.d ∧
      ((Op.declare d).run g w).1.st.heap = w.st.heap ∧ ((Op.declare d).run g w).1.st.made d = true := by
  simp [Op.run, declare]

/-- **The first read evaluates a derived, once** (derived.lazy). -/
theorem first_read (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (h : w.st.d.runs d = 0) :
    (readSt g d w.st).d.runs d = 1 := by
  obtain ⟨_, _, _, _, ho⟩ := read_ok g d hw.st
  cases ho with
  | kept _ h1 => exact absurd ((hw.st.none_iff d).2 h) h1
  | evaluated _ _ _ _ _ h1 => rw [h1.runs]; show w.st.d.runs d + 1 = 1; omega

/-- **An evaluated derived was read, or assigned** (derived.lazy): AssignDerived evaluates a derived that needs
  it (step 2 of sec-assignderived), and nothing else evaluates a derived that no program read. -/
theorem evaluated_was_read (g : Graph P) {w : W P} (h : Reachable g w) (d : Nat) (hr : 0 < w.st.d.runs d) :
    0 < w.st.rd d ∨ 0 < w.st.asn d := h.inv.st.why d hr

/-- An operation that does not read or assign derived `d`. -/
def Act.Avoids (d : Nat) : Act P → Prop
  | .get _ s => s ≠ .der d
  | .assign d' _ => d' ≠ d
  | .update d' _ _ => d' ≠ d
  | _ => True

/-- A program that, on every path, neither reads nor assigns derived `d`. -/
def Code.Avoids (d : Nat) : Code P → Prop
  | .ret _ => True
  | .throw _ => True
  | .act a k => a.Avoids d ∧ ∀ x, (k x).Avoids d
  | .var _ k => ∀ i, (k i).Avoids d

/-- The initializer of another derived does not mention `d`. -/
def Decl.Avoids (d : Nat) : Decl P → Prop
  | .expr c => c.Avoids d
  | .byFn c => c.Avoids d
  | .byVal _ => True

def Op.Avoids (d : Nat) : Op P → Prop
  | .handler c => c.Avoids d
  | _ => True

/-- No program read or assigned `d`. -/
def Unread (d : Nat) (st : St P) : Prop := st.rd d = 0 ∧ st.asn d = 0

/-- UpdateDerived of a derived that was read or assigned does not read `d`. -/
def UnOK (N : Ora P) (d : Nat) (up : Nat → St P → St P) (j : Nat) : Prop :=
  ∀ st, Inv N st → (0 < st.rd j ∨ 0 < st.asn j) → Unread d st → Unread d (up j st)

theorem proxify_counts (v : JV P) (st : St P) (r : Run P) : (proxify v st r).1.rd = st.rd ∧ (proxify v st r).1.asn = st.asn := by
  unfold proxify; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem writeSrc_counts (N : Ora P) (m : Mode) (i : Nat) (v : JV P) (st : St P) :
    (writeSrc N m i v st).rd = st.rd ∧ (writeSrc N m i v st).asn = st.asn := by
  unfold writeSrc; split <;> exact ⟨rfl, rfl⟩

section unread
variable {N : Ora P} {up : Nat → St P → St P} {m : Mode} {n d : Nat}

theorem readSig_unread {st : St P} {r : Run P} (hun : ∀ j, m.below j = true → UnOK N d up j) (hp : Pre N m n st r)
    (t : Bool) (s : Sig) (hs : s ≠ .der d) (hu : Unread d st) : Unread d (readSig up m t s st r).st := by
  unfold readSig
  cases s with
  | src i => exact hu
  | der j =>
    have hj : d ≠ j := fun h => hs (by rw [h])
    dsimp only
    split
    · exact hu
    split
    · exact hu
    rename_i hb
    have hq : Quiet n st { st with rd := fset st.rd j (st.rd j + 1) } :=
      { Quiet.refl n st with rd := fun i => by simp only [fset]; split <;> simp_all }
    exact hun j (by simpa using hb) _ (hq.inv hp.inv) (.inl (by simp)) ⟨by simp [fset, hj, hu.1], hu.2⟩

theorem assignD_unread {st : St P} {r : Run P} (hun : ∀ j, m.below j = true → UnOK N d up j) (hp : Pre N m n st r)
    (j : Nat) (v : JV P) (hj : j ≠ d) (hu : Unread d st) : Unread d (assignD N up m j v st r).st := by
  unfold assignD
  split
  · exact hu
  rename_i hm
  split
  · exact hu
  have hb : m.below j = true := by cases m <;> simp_all [Mode.isDer, Mode.below]
  have := hun j hb _ (asn_grows N st j hp.inv).2 (.inr (by simp)) ⟨hu.1, by simp [fset, Ne.symm hj, hu.2]⟩
  exact this

theorem step_unread {st : St P} {r : Run P} (hup : ∀ j, m.below j = true → UpOK N up j)
    (hun : ∀ j, m.below j = true → UnOK N d up j) (hp : Pre N m n st r) (a : Act P) (ha : a.Avoids d) (hu : Unread d st) :
    Unread d (step N up m a st r).st := by
  have hw : ∀ i v, Unread d (writeSrc N m i (proxify v st r).2.1 (proxify v st r).1) := by
    intro i v
    obtain ⟨a1, a2⟩ := writeSrc_counts N m i (proxify v st r).2.1 (proxify v st r).1
    obtain ⟨b1, b2⟩ := proxify_counts v st r
    exact ⟨by rw [a1, b1]; exact hu.1, by rw [a2, b2]; exact hu.2⟩
  unfold step
  cases a with
  | get t s => exact readSig_unread hun hp t s ha hu
  | prop o key =>
    dsimp only
    split
    · split
      · exact hu
      · split
        · exact readSig_unread hun hp true _ (by simp) hu
        · exact hu
      · exact hu
    · exact hu
    · exact hu
  | setProp o key v =>
    dsimp only
    split
    · split
      · exact hu
      · split
        · exact hu
        · split
          · exact hw _ v
          · exact hu
      · exact hu
    · exact hu
    · exact hu
  | set i v =>
    dsimp only
    split
    · exact hu
    · exact hw i v
  | assign j v => exact assignD_unread hun hp j v ha hu
  | update j pre inc =>
    dsimp only
    have h1 := readSig_ok hup hp true (.der j)
    have h2 := readSig_unread hun hp true (.der j) (fun h => ha (Sig.der.inj h)) hu
    generalize readSig up m true (.der j) st r = o at h1 h2
    split
    · exact h2
    · split
      · exact h2
      · exact assignD_unread hun (h1.pre hp) j _ ha h2
  | obj ps => exact hu
  | state v => obtain ⟨b1, b2⟩ := proxify_counts v st r; exact ⟨by rw [b1]; exact hu.1, by rw [b2]; exact hu.2⟩
  | signal => exact hu

theorem exec_unread (hup : ∀ j, m.below j = true → UpOK N up j) (hun : ∀ j, m.below j = true → UnOK N d up j) :
    ∀ (c : Code P) (st : St P) (r : Run P), Pre N m n st r → c.Avoids d → Unread d st → Unread d (exec N up m c st r).st
  | .ret _, _, _, _, _, hu => hu
  | .throw _, _, _, _, _, hu => hu
  | .act a k, st, r, hp, hc, hu =>
    exec_unread hup hun (k (step N up m a st r).res) _ _ ((step_ok hup hp a).pre hp) (hc.2 _)
      (step_unread hup hun hp a hc.1 hu)
  | .var v k, st, r, hp, hc, hu => by
    obtain ⟨q, ha, ho⟩ := newVar_quiet v st r hp.src
    have h1 : Post N m n st r ⟨(newVar v st r).1, .ok .undef, (newVar v st r).2.2⟩ := by
      refine Post.quiet hp q ha (fun hd i hi => ?_)
      rcases ho i hi with h | h
      · exact hp.own hd i h
      · exact h
    obtain ⟨b1, b2⟩ := proxify_counts v st r
    exact exec_unread hup hun (k (newVar v st r).2.1) _ _ (h1.pre hp) (hc _)
      ⟨by show (proxify v st r).1.rd d = 0; rw [b1]; exact hu.1, by show (proxify v st r).1.asn d = 0; rw [b2]; exact hu.2⟩

theorem checkDeps_unread {P : Type} [DecidableEq P] {N : Ora P} {up : Nat → St P → St P} {d : Nat} :
    ∀ (l : List (Dep (Cmp P))) (st : St P), Inv N st →
    (∀ e ∈ l, ∀ m, e.sig = .der m → 0 < st.rd m ∧ UpOK N up m ∧ UnOK N d up m) → Unread d st →
    Unread d (checkDeps up l st).2
  | [], _, _, _, hu => hu
  | e :: rest, st, hi, hl, hu => by
    have h1 : Grows st (bring up e.sig st) ∧ Inv N (bring up e.sig st) ∧ Unread d (bring up e.sig st) := by
      cases hs : e.sig with
      | src i => exact ⟨Grows.refl st, hi, hu⟩
      | der j =>
        obtain ⟨hr, h1, h2⟩ := hl e (List.mem_cons_self ..) j hs
        exact ⟨(h1 st hi (.inl hr)).1.toGrows, (h1 st hi (.inl hr)).2.1, h2 st hi (.inl hr) hu⟩
    unfold checkDeps
    generalize bring up e.sig st = st1 at h1
    obtain ⟨a, b, c⟩ := h1
    dsimp only
    split
    · exact checkDeps_unread rest st1 b (fun e' he' m hm => by
        obtain ⟨x, y⟩ := hl e' (List.mem_cons_of_mem _ he') m hm
        exact ⟨Nat.lt_of_lt_of_le x (a.rd m), y⟩) c
    · exact c

end unread

theorem commit_counts (N : Ora P) (k : Nat) (o : Out P) : (commit N k o).rd = o.st.rd ∧ (commit N k o).asn = o.st.asn := by
  unfold commit; exact ⟨rfl, rfl⟩

theorem upd_unread (g : Graph P) (d : Nat) (hg : ∀ j, j ≠ d → (g.decl j).Avoids d) (k : Nat) : UnOK g.N d (upd g) k := by
  intro st hi hr hu
  have hkd : k ≠ d := by
    intro h; subst h
    rcases hr with h | h
    · have := hu.1; omega
    · have := hu.2; omega
  rw [upd_eq]
  have hup : ∀ j, j < k → UpOK g.N (upBelow g k) j := fun j hj => upBelow_ok g hj
  have hun : ∀ j, j < k → UnOK g.N d (upBelow g k) j := by
    intro j hj st' hi' hr' hu'
    simp only [upBelow, hj, ite_true]; exact upd_unread g d hg j st' hi' hr' hu'
  have hdep : ∀ e ∈ st.d.deps k, ∀ m, e.sig = .der m → 0 < st.rd m ∧ UpOK g.N (upBelow g k) m ∧ UnOK g.N d (upBelow g k) m :=
    fun e he m hm => ⟨hi.seen k e he m hm, hup m (hi.below k e he m hm), hun m (hi.below k e he m hm)⟩
  show Unread d (updStep g (upBelow g k) k st)
  have hq : let q := (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps (upBelow g k) (st.d.deps k) st)
      Inv g.N q.2 ∧ Unread d q.2 := by
    dsimp only
    split
    · exact ⟨hi, hu⟩
    · refine ⟨?_, checkDeps_unread _ _ hi hdep hu⟩
      exact (checkDeps_ok (N := g.N) k st.nsrc (st.d.deps k) st hi (Nat.le_refl _)
        (fun e he m hm => ⟨hi.below k e he m hm, (hdep e he m hm).1, (hdep e he m hm).2.1⟩)).2.1
  unfold updStep
  generalize (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps (upBelow g k) (st.d.deps k) st) = q at hq
  obtain ⟨h1, h2⟩ := hq
  dsimp only
  split
  · obtain ⟨c1, c2⟩ := commit_counts g.N k (call g.N (upBelow g k) k (g.decl k) q.2)
    have hcall : Unread d (call g.N (upBelow g k) k (g.decl k) q.2).st := by
      have hc := hg k hkd
      have hx : ∀ c : Code P, c.Avoids d → Unread d (exec g.N (upBelow g k) (.derived k) c q.2 {}).st := fun c hc =>
        exec_unread (n := q.2.nsrc) (fun j h => hup j (below_lt h)) (fun j h => hun j (below_lt h)) c q.2 {}
          (Pre.start _ h1 (Nat.le_refl _)) hc h2
      unfold call
      cases h : g.decl k with
      | expr c => exact hx c (by rw [h] at hc; exact hc)
      | byFn c => exact hx c (by rw [h] at hc; exact hc)
      | byVal v => exact h2
    exact ⟨by rw [c1]; exact hcall.1, by rw [c2]; exact hcall.2⟩
  · exact h2
termination_by k

/-- **A derived that is never read is never evaluated** (derived.lazy). If no code of the program mentions `d`
  (no event handler, no effect, no other derived reads or assigns it), its function is never called, whatever
  is written and flushed, in any order. -/
theorem never_read_never_evaluated (g : Graph P) (d : Nat) (hg : ∀ j, j ≠ d → (g.decl j).Avoids d)
    (he : ∀ e, (g.eff e).Avoids d) (vals : List (JV P)) (ops : List (Op P)) (ho : ∀ o ∈ ops, o.Avoids d) :
    (runOps g (W.init vals) ops).st.d.runs d = 0 := by
  have hup : ∀ (m : Mode) j, m.below j = true → UpOK g.N (upd g) j := fun _ j _ => upd_ok g j
  have hun : ∀ (m : Mode) j, m.below j = true → UnOK g.N d (upd g) j := fun _ j _ => upd_unread g d hg j
  have hrunE : ∀ (e : Nat) (w : W P), WInv g.N w → Unread d w.st → Unread d (runE g e w).st := fun e w hw hu =>
    exec_unread (n := w.st.nsrc) (hup .effect) (hun .effect) (g.eff e) w.st {} (Pre.start _ hw.st (Nat.le_refl _)) (he e) hu
  have hvisit : ∀ (e : Nat) (w : W P), WInv g.N w → Unread d w.st → Unread d (visit g w e).st := by
    intro e w hw hu
    have hq : let q := (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st))
        Grows w.st q.2 ∧ Inv g.N q.2 ∧ Unread d q.2 := by
      dsimp only
      split
      · obtain ⟨a, b, _⟩ := checkAll_ok g w.st hw.st (w.edeps e) (hw.recs e)
        exact ⟨a, b, checkDeps_unread _ _ hw.st
          (fun dp hd m hm => ⟨(hw.recs e dp hd).2 m hm, upd_ok g m, upd_unread g d hg m⟩) hu⟩
      · exact ⟨Grows.refl _, hw.st, hu⟩
    unfold visit
    generalize (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st)) = q at hq
    dsimp only at hq ⊢
    split
    · exact hrunE e _ (Later.ofSt hw hq.1 hq.2.1).1 hq.2.2
    · exact hq.2.2
  have hvisits : ∀ (l : List Nat) (w : W P), WInv g.N w → Unread d w.st → Unread d (l.foldl (visit g) w).st := by
    intro l
    induction l with
    | nil => intro w _ hu; exact hu
    | cons e l ih => intro w hw hu; exact ih _ (visit_ok g hw e).1 (hvisit e w hw hu)
  have hflush : ∀ (n : Nat) (w : W P), WInv g.N w → Unread d w.st → Unread d (flush g n w).st := by
    intro n
    induction n with
    | zero => intro w _ hu; exact hu
    | succ n ih =>
      intro w hw hu
      have h1 := hvisits (List.range g.nEff) w hw hu
      unfold flush round
      dsimp only
      split
      · exact h1
      · exact ih _ (visits_ok g _ hw).1 h1
  have key : ∀ (ops : List (Op P)) (w : W P), WInv g.N w → Unread d w.st → (∀ o ∈ ops, o.Avoids d) →
      WInv g.N (runOps g w ops) ∧ Unread d (runOps g w ops).st := by
    intro ops
    induction ops with
    | nil => intro w hw hu _; exact ⟨hw, hu⟩
    | cons o ops ih =>
      intro w hw hu ho
      refine ih _ (op_ok g o hw).1 ?_ (fun o' h => ho o' (List.mem_cons_of_mem _ h))
      have hoa := ho o (List.mem_cons_self ..)
      cases o with
      | declare k => exact hu
      | handler c =>
        exact exec_unread (n := w.st.nsrc) (hup .none) (hun .none) c w.st {} (Pre.start _ hw.st (Nat.le_refl _)) hoa hu
      | flush n => exact hflush n w hw hu
      | disconnect k => simp only [Op.run, disconnect]; split <;> exact hu
  obtain ⟨h1, h2⟩ := key ops _ (init_winv g.N vals) ⟨rfl, rfl⟩ ho
  by_cases h : (runOps g (W.init vals) ops).st.d.runs d = 0
  · exact h
  · have := h1.st.why d (by omega)
    have := h2.1; have := h2.2; omega

/-! ### derived.not-callable -/

/-- **An argument of `$derived.by` that is not callable** (derived.not-callable): the declaration completes
  normally (`declare_lazy`), and each evaluation of the derived ends with a TypeError: a new error object
  (its address is not one of the heap before the read), which the read throws. The evaluation read nothing,
  so the derived has no dependency. -/
theorem not_callable (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (hd : w.st.made d = true) (v : JV P)
    (hv : g.decl d = .byVal v) (hr : ((readOp d).run g w).1.st.d.runs d ≠ w.st.d.runs d) :
    ∃ a, ((readOp d).run g w).2 = .error (.obj a) ∧ ((readOp d).run g w).1.st.heap[a]? = some (.err "TypeError") ∧
      w.st.heap[a]? = none ∧ ((readOp d).run g w).1.st.d.deps d = [] := by
  rw [readOp_run g hd] at hr ⊢
  dsimp only at hr ⊢
  obtain ⟨hE, _, _, _, ho⟩ := read_ok g d hw.st
  cases ho with
  | kept h => exact absurd h.runs hr
  | evaluated s h1 _ _ _ h2 h3 h4 =>
    rw [hv] at h2 h3 h4
    have hres : (call g.N (upBelow g d) d (.byVal v) s).res = .error (.obj s.heap.length) := rfl
    have h5 := h2.ne (by rw [hres]; simp [same])
    refine ⟨s.heap.length, ?_, ?_, ?_, h3⟩
    · simp only [XM.DS.cur]; rw [h5.1, hres]; rfl
    · rw [h4]; simp [call, throwErr]
    · rw [List.getElem?_eq_none_iff]
      apply Nat.le_of_not_lt; intro hlt
      obtain ⟨y, hy, _⟩ := h1.heap s.heap.length w.st.heap[s.heap.length] (List.getElem?_eq_getElem hlt)
      simp at hy

/-- **The TypeError is memoized as any exception** (derived.not-callable, derived.error): after a first read of
  a derived whose argument is not callable, every later read throws the same error object, without an
  evaluation, whatever happens in between, until the derived is assigned. -/
theorem not_callable_memo (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (hd : w.st.made d = true)
    (hdeps : ((readOp d).run g w).1.st.d.deps d = []) (ops : List (Op P)) :
    let r1 := (readOp d).run g w
    let r3 := (readOp d).run g (runOps g r1.1 ops)
    r3.1.st.cuts d = r1.1.st.cuts d → r3.1.st.asn d = r1.1.st.asn d →
    r3.2 = r1.2 ∧ r3.1.st.d.runs d = r1.1.st.d.runs d := by
  intro r1 r3 hc ha
  exact memo_value g hw d hd ops hc ha (fun e he => by rw [hdeps] at he; exact absurd he List.not_mem_nil)

/-! ### derived.equality -/

/-- Derived `j` is unchanged by UpdateDerived in state `st`: it is not evaluated, or its new result is a
  value strictly equal to its value (derived.equality). -/
def Same (g : Graph P) (j : Nat) (st : St P) : Prop :=
  (upd g j st).d.runs j = st.d.runs j ∨ ∃ res, (upd g j st).last j = some res ∧ same g.N (st.d.dval j) res = true

/-- **When a derived changes** (derived.equality, sec-setderivedvalue): UpdateDerived keeps the version of `j`, and
  then its value, exactly when `j` is not evaluated or its new result is strictly equal to its value; the
  result of any other evaluation is stored with a new version. -/
theorem version_iff (g : Graph P) {st : St P} (hi : Inv g.N st) (j : Nat) (hr : 0 < st.rd j ∨ 0 < st.asn j) :
    ((upd g j st).d.dver j = st.d.dver j ↔ Same g j st) ∧
    (Same g j st → (upd g j st).d.dval j = st.d.dval j) ∧
    (¬ Same g j st → ∃ res, (upd g j st).last j = some res ∧ (upd g j st).d.dval j = some res) := by
  have ho := upd_cases g j st hi hr
  cases ho with
  | kept h => exact ⟨⟨fun _ => .inl h.runs, fun _ => h.dver⟩, fun _ => h.dval, fun hn => absurd (.inl h.runs) hn⟩
  | evaluated s _ _ _ _ h =>
    have hsame : Same g j st ↔ same g.N (st.d.dval j) (call g.N (upBelow g j) j (g.decl j) s).res = true := by
      constructor
      · rintro (h' | ⟨res, h1, h2⟩)
        · rw [h.runs] at h'; omega
        · rw [h.last] at h1; rw [Option.some.inj h1]; exact h2
      · intro h'; exact .inr ⟨_, h.last, h'⟩
    rw [hsame]
    refine ⟨⟨fun hv => ?_, fun h' => (h.eq h').2⟩, fun h' => (h.eq h').1, fun h' => ⟨_, h.last, (h.ne (by simpa using h')).1⟩⟩
    cases h' : same g.N (st.d.dval j) (call g.N (upBelow g j) j (g.decl j) s).res
    · have := (h.ne h').2; omega
    · rfl

/-- The check of a reaction that depends only on derived `j`. -/
theorem checkDeps_only {up : Nat → St P → St P} {j ver : Nat} {st : St P} (hid : up j (up j st) = up j st) :
    ∀ (l : List (Dep (Cmp P))), (∀ e ∈ l, e.sig = .der j ∧ e.ver = ver) →
    ((checkDeps up l (up j st)) = if l = [] ∨ (up j st).d.dver j = ver then (false, up j st) else (true, up j st)) ∧
    (l ≠ [] → checkDeps up l st = if (up j st).d.dver j = ver then (false, up j st) else (true, up j st))
  | [], _ => ⟨by simp [checkDeps], fun h => absurd rfl h⟩
  | e :: l, h => by
    obtain ⟨h1, h2⟩ := h e (List.mem_cons_self ..)
    obtain ⟨ih, _⟩ := checkDeps_only hid l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    refine ⟨?_, fun _ => ?_⟩ <;>
    · unfold checkDeps
      simp only [h1, h2, bring, hid, XM.DS.curVer]
      by_cases hv : (up j st).d.dver j = ver
      · simp [hv, ih]
      · simp [hv]

/-- **Effects that depend only on a derived** (derived.equality): an effect whose dependencies are the derived
  `j` alone, and that saw its current version, is run again by a flush that visits it if and only if `j`
  changes: that is, `j` is evaluated again and its new result is not strictly equal to its value. The state
  `w` is any state, so this holds at any point of a flush. -/
theorem effect_reruns_iff (g : Graph P) {w : W P} (hw : WInv g.N w) (e j : Nat) (hran : w.eran e = true)
    (hne : w.edeps e ≠ []) (hdep : ∀ dp ∈ w.edeps e, dp.sig = .der j ∧ dp.ver = w.st.d.dver j) :
    (visit g w e).eruns e = w.eruns e ↔ Same g j w.st := by
  have hr : 0 < w.st.rd j := by
    obtain ⟨dp, l, hl⟩ := List.exists_cons_of_ne_nil hne
    have hm : dp ∈ w.edeps e := by rw [hl]; exact List.mem_cons_self ..
    exact (hw.recs e dp hm).2 j (hdep dp hm).1
  have hid : upd g j (upd g j w.st) = upd g j w.st := upd_fresh g j _ (upd_ok g j w.st hw.st (.inl hr)).2.2
  rw [← (version_iff g hw.st j (.inl hr)).1]
  unfold visit
  simp only [hran, ite_true, (checkDeps_only hid (w.edeps e) hdep).2 hne]
  by_cases hv : (upd g j w.st).d.dver j = w.st.d.dver j
  · simp [hv]
  · simp [hv, runE]

/-- **Deriveds that depend only on a derived** (derived.equality, derived.memo): an evaluated derived `k` whose
  dependencies are the derived `j` alone, and that saw its current version, is evaluated by a read if and
  only if `j` changes. -/
theorem derived_reruns_iff (g : Graph P) {st : St P} (hi : Inv g.N st) (k j : Nat) (hval : st.d.dval k ≠ none)
    (hforce : st.d.force k = false) (hr : 0 < st.rd k) (hne : st.d.deps k ≠ [])
    (hdep : ∀ dp ∈ st.d.deps k, dp.sig = .der j ∧ dp.ver = st.d.dver j) :
    (upd g k st).d.runs k = st.d.runs k ↔ Same g j st := by
  obtain ⟨dp, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hm : dp ∈ st.d.deps k := by rw [hl]; exact List.mem_cons_self ..
  have hjk : j < k := hi.below k dp hm j (hdep dp hm).1
  have hrj : 0 < st.rd j := hi.seen k dp hm j (hdep dp hm).1
  have hE := (upd_ok g j st hi (.inl hrj))
  have hid : upd g j (upd g j st) = upd g j st := upd_fresh g j _ hE.2.2
  have hb : ∀ s, upBelow g k j s = upd g j s := fun s => by simp [upBelow, hjk]
  rw [← (version_iff g hi j (.inl hrj)).1]
  have hck := (checkDeps_only (up := upBelow g k) (st := st) (by rw [hb, hb]; exact hid) (st.d.deps k) hdep).2 hne
  rw [hb] at hck
  have hkk := hE.1.above k (by omega)
  have ho := upd_cases g k st hi (.inl hr)
  constructor
  · intro h
    cases ho with
    | evaluated _ _ _ _ _ h' => rw [h'.runs] at h; omega
    | kept h1 _ _ h2 =>
      -- the version of `j` at the end is the recorded one, and `j` is evaluated at most once
      have h3 := (h2 dp hm).2
      rw [(hdep dp hm).1, (hdep dp hm).2] at h3
      simp only [XM.DS.curVer] at h3
      by_cases hv : (upd g j st).d.dver j = st.d.dver j
      · exact hv
      · exfalso
        have : upd g k st = commit g.N k (call g.N (upBelow g k) k (g.decl k) (upd g j st)) := by
          rw [upd_eq]
          show updStep g (upBelow g k) k st = _
          unfold updStep
          have hc : ((st.d.dval k).isNone || st.d.force k) = false := by simp [hforce, Option.isSome_iff_ne_none.mpr hval]
          simp only [hc, Bool.false_eq_true, ite_false, hck, hv, ite_true]
        have hr' : (upd g k st).d.runs k = (call g.N (upBelow g k) k (g.decl k) (upd g j st)).st.d.runs k + 1 := by
          rw [this]; unfold commit; dsimp only; split <;> simp
        have hc := (call_ok (fun j hj => upBelow_ok g (k := k) hj) (g.decl k) hE.2.1 (Nat.le_refl _)).1.runs_le k
        have := hkk.runs
        omega
  · intro h
    rw [upd_eq]
    show (updStep g (upBelow g k) k st).d.runs k = _
    unfold updStep
    have hc : ((st.d.dval k).isNone || st.d.force k) = false := by simp [hforce, Option.isSome_iff_ne_none.mpr hval]
    simp only [hc, Bool.false_eq_true, ite_false, hck, h, ite_true]
    exact hkk.runs

/-- **A flush runs no effect without a changed dependency** (derived.equality): whatever the other effects do
  during the flush, an effect that has run and none of whose recorded dependencies has a new version at the
  end of the flush did not run. -/
theorem flush_unchanged (g : Graph P) {w : W P} (hw : WInv g.N w) (n e : Nat) (hran : w.eran e = true)
    (hu : ∀ dp ∈ w.edeps e, (flush g n w).st.d.curVer dp.sig = dp.ver) : (flush g n w).eruns e = w.eruns e := by
  rcases (flush_ok g n hw).2.eff e with h | ⟨_, h⟩
  · exact h.1
  · rcases h with h | ⟨dp, hd, h⟩
    · rw [hran] at h; cases h
    · have := hu dp hd; omega

/-- **`NaN`** (derived.equality): since `NaN` is not strictly equal to itself, a derived whose new result is `NaN`
  changes on every evaluation, also if its value was `NaN`. -/
theorem nan_changes (g : Graph P) {st : St P} (hi : Inv g.N st) (j : Nat) (hr : 0 < st.rd j ∨ 0 < st.asn j) (nan : P)
    (hnan : ∀ q, g.N.strictEq nan q = false) (hrun : (upd g j st).d.runs j ≠ st.d.runs j)
    (hl : (upd g j st).last j = some (.ok (.prim nan))) : (upd g j st).d.dver j ≠ st.d.dver j := by
  rw [Ne, (version_iff g hi j hr).1]
  rintro (h | ⟨res, h1, h2⟩)
  · exact hrun h
  · rw [hl] at h1; cases h1
    unfold same at h2
    split at h2
    · rename_i w _ h3 h4; cases h4
      cases w <;> simp [jsEq, hnan] at h2
    · cases h2

/-- **A new object is a change** (derived.equality), whatever the objects contain: a derived whose new result is an
  object other than its value changes. -/
theorem object_changes (g : Graph P) {st : St P} (hi : Inv g.N st) (j : Nat) (hr : 0 < st.rd j ∨ 0 < st.asn j) (a : Nat)
    (hrun : (upd g j st).d.runs j ≠ st.d.runs j) (hl : (upd g j st).last j = some (.ok (.obj a)))
    (hne : st.d.dval j ≠ some (.ok (.obj a))) :
    (upd g j st).d.dver j ≠ st.d.dver j ∧ (upd g j st).d.dval j = some (.ok (.obj a)) := by
  have hn : ¬ Same g j st := by
    rintro (h | ⟨res, h1, h2⟩)
    · exact hrun h
    · rw [hl] at h1; cases h1
      unfold same at h2
      split at h2
      · rename_i w _ h3 h4; cases h4
        cases w with
        | obj b => simp only [jsEq, decide_eq_true_eq] at h2; subst h2; exact hne h3
        | undef => simp [jsEq] at h2
        | prim p => simp [jsEq] at h2
      · cases h2
  obtain ⟨h1, _, h3⟩ := version_iff g hi j hr
  refine ⟨fun h => hn (h1.1 h), ?_⟩
  obtain ⟨res, h4, h5⟩ := h3 hn
  rw [hl] at h4; cases h4; exact h5

/-- An object literal gives an object that did not exist (reactivity.equality.object-identity). -/
theorem literal_is_new (N : Ora P) (up : Nat → St P → St P) (m : Mode) (ps : List (String × JV P)) (st : St P) (r : Run P) :
    (step N up m (.obj ps) st r).res = .ok (.obj st.heap.length) ∧ st.heap[st.heap.length]? = none := by
  simp [step]

/-- **Signed zeros** (derived.equality): a derived that holds one zero and is evaluated to the other one is
  unchanged, and keeps its value. -/
theorem zeros_equal (g : Graph P) (hz : SignedZeroLaws g.N.toPrimOracle) {st : St P} (hi : Inv g.N st) (j : Nat)
    (hr : 0 < st.rd j ∨ 0 < st.asn j) (p q : P)
    (hpq : (p = g.N.posZero ∧ q = g.N.negZero) ∨ (p = g.N.negZero ∧ q = g.N.posZero))
    (hv : st.d.dval j = some (.ok (.prim p))) (hl : (upd g j st).last j = some (.ok (.prim q))) :
    (upd g j st).d.dver j = st.d.dver j ∧ (upd g j st).d.dval j = some (.ok (.prim p)) := by
  have hs : Same g j st := by
    refine .inr ⟨_, hl, ?_⟩
    rw [hv]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [same, jsEq, hz.pos_neg, hz.neg_pos]
  obtain ⟨h1, h2, _⟩ := version_iff g hi j hr
  exact ⟨h1.2 hs, (h2 hs).trans hv⟩

end SvelteReactivity.Pkg05DerivedEffects02
