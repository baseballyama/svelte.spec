/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: walks that end with an exception, and code outside the
  rendering process.

  * `Cut`: what a walk that ends with an exception leaves (`stepN_cut`): what comes before the failing effect in the walk
    has been updated, and the failing effect, what comes after it and every boundary around it are as before. `CutL.doc` says the same of the document (`DCut`).
  * `Rounds`: the walks of a flush that were completed; `settle_throws`: an exception that leaves the flush left the walk
    after them.
  * `code_step`: code outside the rendering process changes nothing in the instance, unless a boundary takes the
    exception of a derived that the code reads.
-/
import SvelteRender.Pkg16SpecialElements11Log

namespace SvelteRender.Pkg16SpecialElements11

variable {V X : Type}

/-! ## The instance after an exception -/

mutual
/-- `Cut R i i'`: `i'` is the instance `i` after a walk that ended with an exception inside it. `R` relates the parts of
    which the walk was completed to what they are after it. The failing effect is in a part that is as before (`here`);
    the elements, blocks and boundaries around it are the same and show the same branch, content or snippet. -/
inductive Cut (R : List (Inst V X) → List (Inst V X) → Prop) : Inst V X → Inst V X → Prop where
  | here (i) : Cut R i i
  | elem {id t on ks ks'} : CutL R ks ks' → Cut R (.elem id t on ks) (.elem id t on ks')
  | ife {e seen seen' c a b ev ks ks'} : CutL R ks ks' → Cut R (.ife e seen c a b ev ks) (.ife e seen' c a b ev ks')
  | comp {its its' ks ks'} : CutL R ks ks' → Cut R (.comp its ks) (.comp its' ks')
  | script {its its' ks ks'} : (ks' = ks ∨ R ks ks') → Cut R (.comp its ks) (.comp its' ks')
  | main {b ftbl m main main' alt} : CutL R main main' → Cut R (.bnd b ftbl m main alt) (.bnd b ftbl m main' alt)
  | alt {b ftbl m main main' alt alt'} : (main' = main ∨ R main main') → CutL R alt alt' →
      Cut R (.bnd b ftbl m main alt) (.bnd b ftbl m main' alt')
/-- For a fragment: the nodes before the one with the failing effect are completed, those after it are as before. -/
inductive CutL (R : List (Inst V X) → List (Inst V X) → Prop) : List (Inst V X) → List (Inst V X) → Prop where
  | mk {pre pre' i i' post} : R pre pre' → Cut R i i' → CutL R (pre ++ i :: post) (pre' ++ i' :: post)
end

/-- A boundary around the failing effect shows what it showed. -/
theorem Cut.boundary {R : List (Inst V X) → List (Inst V X) → Prop} {b : B V} {ftbl : List (Cm V X)} {m : Mode X}
    {main alt : List (Inst V X)} {i' : Inst V X} (h : Cut R (.bnd b ftbl m main alt) i') :
    ∃ main' alt', i' = .bnd b ftbl m main' alt' := by
  cases h with
  | here => exact ⟨_, _, rfl⟩
  | main h => exact ⟨_, _, rfl⟩
  | alt h h' => exact ⟨_, _, rfl⟩

theorem domL_append (sv : V → String) (sx : X → String) (is js : List (Inst V X)) :
    domL sv sx (is ++ js) = domL sv sx is ++ domL sv sx js := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, domL, ih, List.append_assoc]

/-- `DCut P d d'`: `d'` is the document (or the content of an element) `d` after a walk that ended with an exception. `P` relates
    the nodes of the parts that the walk completed before the failing effect to what they are after it. The nodes at the failing
    effect (`here`) and those after it (`post`) are the same, and so are the elements around it. -/
inductive DCut (P : List DN → List DN → Prop) : List DN → List DN → Prop where
  | here (d) : DCut P d d
  | elem {id t d d'} : DCut P d d' → DCut P [.elem id t d] [.elem id t d']
  | after {d d'} : P d d' → DCut P d d'
  | seq {pre pre' d d' post} : P pre pre' → DCut P d d' → DCut P (pre ++ d ++ post) (pre' ++ d' ++ post)

/-- If the parts that were completed have the nodes that they had, the document is the one before the walk. -/
theorem DCut.eq {d d' : List DN} (h : DCut Eq d d') : d' = d := by
  induction h with
  | here => rfl
  | elem _ ih => rw [ih]
  | after h => exact h.symm
  | seq h _ ih => rw [h, ih]

/-- The nodes of two instances that `R` relates. -/
def Doms (sv : V → String) (sx : X → String) (R : List (Inst V X) → List (Inst V X) → Prop) (d d' : List DN) : Prop :=
  ∃ is is', R is is' ∧ d = domL sv sx is ∧ d' = domL sv sx is'

mutual
theorem Cut.doc {R : List (Inst V X) → List (Inst V X) → Prop} (sv : V → String) (sx : X → String) : ∀ {i i' : Inst V X},
    Cut R i i' → DCut (Doms sv sx R) (dom sv sx i) (dom sv sx i')
  | _, _, .here _ => .here _
  | _, _, .elem h => .elem (CutL.doc sv sx h)
  | _, _, .ife h => CutL.doc sv sx h
  | _, _, .comp h => CutL.doc sv sx h
  | _, _, .script h => by
    rcases h with rfl | h
    · exact .here _
    · exact .after ⟨_, _, h, rfl, rfl⟩
  | _, _, .main (m := m) h => by
    cases m
    · exact CutL.doc sv sx h
    all_goals exact .here _
  | _, _, .alt (m := m) h h' => by
    cases m
    · rcases h with rfl | h
      · exact .here _
      · exact .after ⟨_, _, h, rfl, rfl⟩
    all_goals exact CutL.doc sv sx h'
/-- What `CutL` says about the document. -/
theorem CutL.doc {R : List (Inst V X) → List (Inst V X) → Prop} (sv : V → String) (sx : X → String) : ∀ {is is' : List (Inst V X)},
    CutL R is is' → DCut (Doms sv sx R) (domL sv sx is) (domL sv sx is')
  | _, _, .mk h h' => by
    simp only [domL_append, domL, ← List.append_assoc]
    exact .seq ⟨_, _, h, rfl, rfl⟩ (Cut.doc sv sx h')
end

variable [Vals V] (cfg : Cfg V X) (env : Env V)

/-- A walk over `is` was completed and left `is'`. -/
def Done (p : Phase) (is is' : List (Inst V X)) : Prop :=
  ∃ ds S s s', stepL cfg env p is ds S s = (is', s', none)

/-- A walk over `is` from the state `s` failed in the node `i` after it was completed for the nodes `pre` before it. -/
def CutAt (p : Phase) (ds : List (D V X)) (S : List (B V)) (s : St V X) (is is' : List (Inst V X)) : Prop :=
  ∃ pre i post pre' i' s1, is = pre ++ i :: post ∧ is' = pre' ++ i' :: post ∧ stepL cfg env p pre ds S s = (pre', s1, none) ∧
    Cut (Done cfg env p) i i'

variable {cfg env} in
theorem CutAt.cut {p : Phase} {ds : List (D V X)} {S : List (B V)} {s : St V X} {is is' : List (Inst V X)}
    (h : CutAt cfg env p ds S s is is') : CutL (Done cfg env p) is is' := by
  obtain ⟨pre, i, post, pre', i', s1, rfl, rfl, h1, h2⟩ := h
  exact .mk ⟨_, _, _, _, h1⟩ h2

mutual
/-- A walk that ends with an exception which no boundary inside the instance took. -/
theorem stepN_cut (p : Phase) : ∀ (i : Inst V X) (ds : List (D V X)) (S : List (B V)) (s : St V X) {i' : Inst V X} {s' : St V X} {e : Exn X},
    stepN cfg env p i ds S s = (i', s', some e) → Cut (Done cfg env p) i i'
  | .none, _, _, _, _, _, _, h | .lit _ _, _, _, _, _, _, _, h | .err _ _, _, _, _, _, _, _, h | .wait, _, _, _, _, _, _, h => by
    simp [stepN] at h
  | .text id e seen v, ds, S, s, _, _, _, h => by
    simp only [stepN] at h
    split at h
    · split at h
      · simp at h
      · simp at h
      · simp only [Prod.mk.injEq] at h; rw [← h.1]; exact .here _
    · simp at h
  | .elem id t on ks, ds, S, s, _, _, _, h => by
    simp only [stepN] at h
    split at h
    · simp only [Prod.mk.injEq] at h; rw [← h.1]; exact .here _
    · simp only [Prod.mk.injEq] at h
      rw [← h.1]
      exact .elem (stepL_cut p ks _ _ _ (Prod.ext rfl h.2)).cut
  | .ife c seen b0 a b ev ks, ds, S, s, _, _, _, h => by
    simp only [stepN] at h
    split at h
    · simp only [Prod.mk.injEq] at h; rw [← h.1]; exact .here _
    · simp only [Prod.mk.injEq] at h
      rw [← h.1]
      exact .ife (stepL_cut p ks _ _ _ (Prod.ext rfl h.2)).cut
    · split at h
      · simp only [Prod.mk.injEq] at h
        rw [← h.1]
        exact .ife (stepL_cut p ks _ _ _ (Prod.ext rfl h.2)).cut
      · split at h
        · simp at h
        · simp only [Prod.mk.injEq] at h; rw [← h.1]; exact .here _
  | .comp its ks, ds, S, s, _, _, _, h => by
    simp only [stepN] at h
    split at h
    · split at h
      · rename_i h1
        simp only [Prod.mk.injEq] at h
        rw [← h.1]
        exact .comp (stepL_cut p ks _ _ _ h1).cut
      · rename_i h1
        simp only [Prod.mk.injEq] at h
        rw [← h.1]
        exact .script (.inr ⟨_, _, _, _, h1⟩)
    · split at h
      · simp only [Prod.mk.injEq] at h
        rw [← h.1]
        exact .script (.inl rfl)
      · simp only [Prod.mk.injEq] at h
        rw [← h.1]
        exact .comp (stepL_cut p ks _ _ _ (Prod.ext rfl h.2)).cut
  | .bnd b ftbl m main alt, ds, S, s, i', s', e, h => by
    have guard : ∀ {i : Inst V X} {t : St V X} {r : Option (Exn X)}, guardB env b ftbl S.length (i, t, r) = (i', s', some e) →
        (i, t, r) = (i', s', some e) := by
      intro i t r h
      unfold guardB at h
      cases r with
      | none => simp at h
      | some e' =>
        dsimp only at h
        cases hc : catches env b S.length e' with
        | some x => rw [hc] at h; simp at h
        | none => rw [hc] at h; exact h
    cases m with
    | content =>
      simp only [stepN] at h
      have h1 := guard h
      simp only [Prod.mk.injEq] at h1
      rw [← h1.1]
      exact .main (stepL_cut p main _ _ _ (Prod.ext rfl (Prod.ext h1.2.1 h1.2.2))).cut
    | failed x =>
      simp only [stepN] at h
      have h1 := guard h
      simp only [Prod.mk.injEq] at h1
      rw [← h1.1]
      exact .alt (.inl rfl) (stepL_cut p alt _ _ _ (Prod.ext rfl (Prod.ext h1.2.1 h1.2.2))).cut
    | hold x f =>
      simp only [stepN] at h
      split at h
      · unfold failB at h
        split at h
        · simp only [Prod.mk.injEq] at h; rw [← h.1]; exact .here _
        · split at h
          · simp at h
          · simp at h
          · simp only [Prod.mk.injEq] at h; rw [← h.1]; exact .here _
          · split at h
            · simp at h
            · simp only [Prod.mk.injEq] at h; rw [← h.1]; exact .here _
      · simp at h
    | pending =>
      simp only [stepN] at h
      split at h
      · rename_i h1
        have h2 := guard h
        simp only [Prod.mk.injEq, Option.some.injEq] at h2
        rw [← h2.1]
        split at h1
        · simp at h1
        · exact .main (stepL_cut p main _ _ _ h1).cut
      · rename_i h1
        simp only [Prod.mk.injEq] at h
        rw [← h.1]
        refine .alt ?_ (stepL_cut p alt _ _ _ (Prod.ext rfl h.2)).cut
        split at h1
        · simp only [Prod.mk.injEq] at h1; exact .inl h1.1.symm
        · exact .inr ⟨_, _, _, _, h1⟩
theorem stepL_cut (p : Phase) : ∀ (is : List (Inst V X)) (ds : List (D V X)) (S : List (B V)) (s : St V X) {is' : List (Inst V X)}
    {s' : St V X} {e : Exn X}, stepL cfg env p is ds S s = (is', s', some e) → CutAt cfg env p ds S s is is'
  | [], _, _, _, _, _, _, h => by simp [stepL] at h
  | i :: is, ds, S, s, is', s', e, h => by
    simp only [stepL] at h
    split at h
    · rename_i h1
      simp only [Prod.mk.injEq] at h
      exact ⟨[], i, is, [], _, s, rfl, h.1.symm, rfl, stepN_cut p i _ _ _ h1⟩
    · rename_i i1 s1 h1
      simp only [Prod.mk.injEq] at h
      obtain ⟨pre, j, post, pre', j', s2, h2, h3, h4, h5⟩ := stepL_cut p is _ _ _ (Prod.ext rfl h.2)
      exact ⟨i :: pre, j, post, i1 :: pre', j', s2, by rw [h2]; rfl, h.1.symm.trans (congrArg (i1 :: ·) h3), by simp only [stepL, h1, h4], h5⟩
end

/-! ## The walks of a flush -/

/-- `Rounds k s k' s'`: walks of the flush, each completed, lead from the instance `k` and the state `s` to `k'` and `s'`.
    A walk of a boundary task takes it from the queue. -/
inductive Rounds : List (Inst V X) → St V X → List (Inst V X) → St V X → Prop where
  | refl {k s} : Rounds k s k s
  | step {k s s0 p k1 s1 k2 s2} : (s0 = s ∨ ∃ t ts, s.tasks = t :: ts ∧ s0 = { s with tasks := ts }) →
      stepL cfg env p k [] [] s0 = (k1, s1, none) → Rounds k1 s1 k2 s2 → Rounds k s k2 s2

/-- When an exception leaves a flush, the walks before the failing one were completed, and the failing one left the
    instance as `CutAt` says. -/
theorem settle_throws (n : Nat) (k : List (Inst V X)) (s : St V X) {k' : List (Inst V X)} {s' : St V X} {x : X}
    (h : settle cfg env n k s = (k', s', .flushThrew x)) :
    ∃ p k0 s0 s1, Rounds cfg env k s k0 s0 ∧ (s1 = s0 ∨ ∃ t ts, s0.tasks = t :: ts ∧ s1 = { s0 with tasks := ts }) ∧
      CutAt cfg env p [] [] s1 k0 k' := by
  induction n generalizing k s with
  | zero => simp [settle] at h
  | succ n ih =>
    unfold settle at h
    cases ht : s.tasks with
    | cons t ts =>
      rw [ht] at h
      dsimp only at h
      rcases hr : stepL cfg env (.task t) k [] [] { s with tasks := ts } with ⟨k1, s1, r⟩
      rw [hr] at h
      cases r with
      | some e =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨_, _, _, _, .refl, .inr ⟨t, ts, ht, rfl⟩, stepL_cut cfg env _ _ _ _ _ hr⟩
      | none =>
        obtain ⟨p, k0, s0, s2, h1, h2, h3⟩ := ih _ _ h
        exact ⟨p, k0, s0, s2, .step (.inr ⟨t, ts, ht, rfl⟩) hr h1, h2, h3⟩
    | nil =>
      rw [ht] at h
      dsimp only at h
      rcases hr : stepL cfg env .render k [] [] s with ⟨k1, s1, r⟩
      rw [hr] at h
      cases r with
      | some e =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨_, _, _, _, .refl, .inl rfl, stepL_cut cfg env _ _ _ _ _ hr⟩
      | none =>
        dsimp only at h
        rcases hq : stepL cfg env .effects k1 [] [] s1 with ⟨k2, s2, r⟩
        rw [hq] at h
        cases r with
        | some e =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact ⟨_, _, _, _, .step (.inl rfl) hr .refl, .inl rfl, stepL_cut cfg env _ _ _ _ _ hq⟩
        | none =>
          dsimp only at h
          split at h
          · simp at h
          · obtain ⟨p, k0, s0, s3, h1, h2, h3⟩ := ih _ _ h
            exact ⟨p, k0, s0, s3, .step (.inl rfl) hr (.step (.inl rfl) hq h1), h2, h3⟩

/-- A flush never ends with an exception that is reported: that is for code outside it. -/
theorem settle_not_reported (n : Nat) (k : List (Inst V X)) (s : St V X) {x : X} : (settle cfg env n k s).2.2 ≠ .reported x := by
  induction n generalizing k s with
  | zero => simp [settle]
  | succ n ih =>
    unfold settle
    split
    · split
      · simp
      · exact ih _ _
    · split
      · simp
      · split
        · simp
        · split
          · simp
          · exact ih _ _

/-! ## Code outside the rendering process -/

/-- An event of code outside the rendering process: it ran to its end, an exception of a derived that it reads, or a
    boundary that takes such an exception. -/
def Ev.outer : Ev V X → Bool
  | .ran _ | .threw .derived _ _ | .unhandled .. | .took .. => true
  | _ => false

/-- An event of a derived. -/
def Ev.der : Ev V X → Bool
  | .threw .derived _ _ | .unhandled .. => true
  | _ => false

/-- What the evaluation of deriveds changes of the state: events of deriveds, and no boundary task. -/
def Der (s s' : St V X) : Prop := s'.tasks = s.tasks ∧ ∃ L, s'.log = s.log ++ L ∧ ∀ v ∈ L, v.der = true

omit [Vals V] in
theorem Der.refl (s : St V X) : Der s s := ⟨rfl, [], by simp, by simp⟩

omit [Vals V] in
theorem Der.trans {s1 s2 s3 : St V X} (h : Der s1 s2) (h' : Der s2 s3) : Der s1 s3 := by
  obtain ⟨h1, L, h2, h3⟩ := h
  obtain ⟨h4, M, h5, h6⟩ := h'
  refine ⟨h4.trans h1, L ++ M, by rw [h5, h2, List.append_assoc], ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact h3 v hv
  · exact h6 v hv

omit [Vals V] in
theorem Der.emit {s1 s2 : St V X} (h : Der s1 s2) {v : Ev V X} (hv : v.der = true) : Der s1 (s2.emit v) :=
  h.trans ⟨rfl, [v], rfl, by simpa using hv⟩

omit [Vals V] in
theorem runEx_der {rd : Sig → St V X → St V X × Except (Exn X) V} (h : ∀ g s, Der s (rd g s).1) (e : Ex V X) (s : St V X) :
    Der s (runEx rd e s).1 := by
  induction e generalizing s with
  | ret v => exact .refl s
  | throw x => exact .refl s
  | read g k ih =>
    have h1 := h g s
    simp only [runEx]
    rcases hr : rd g s with ⟨s1, r⟩
    rw [hr] at h1
    cases r with
    | error e => exact h1
    | ok v => exact h1.trans (ih v s1)

omit [Vals V] in
theorem readSig_der {t : Touch V X} (h : ∀ n s, Der s (t n s).1) (g : Sig) (s : St V X) : Der s (readSig env t g s).1 := by
  cases g with
  | src i => exact .refl s
  | der n =>
    have h1 := h n s
    simp only [readSig]
    rcases hr : t n s with ⟨s1, r⟩
    rw [hr] at h1
    rcases r with e | r
    · exact h1
    · cases r <;> exact h1

omit [Vals V] in
theorem evalD_der {rd : Sig → St V X → St V X × Except (Exn X) V} (h : ∀ g s, Der s (rd g s).1) (d : D V X) (s : St V X) :
    Der s (evalD env rd d s).1 := by
  have h1 := runEx_der h d.body s
  unfold evalD
  rcases hr : runEx rd d.body s with ⟨s1, seen, r⟩
  rw [hr] at h1
  match r, h1 with
  | .ok v, h1 => exact h1
  | .error (.to n x), h1 => exact h1
  | .error (.out x), h1 => exact h1
  | .error (.up x), h1 =>
    dsimp only
    split
    · split
      · exact h1.emit rfl
      · exact h1.emit rfl
    · exact h1

theorem chk_der {t : Touch V X} (h : ∀ n s, Der s (t n s).1) (l : Seen V) (s : St V X) : Der s (chk t l s).1 := by
  induction l generalizing s with
  | nil => exact .refl s
  | cons p l ih =>
    obtain ⟨g, v⟩ := p
    cases g with
    | src i => exact ih s
    | der n =>
      have h1 := h n s
      simp only [chk]
      rcases hr : t n s with ⟨s1, r⟩
      rw [hr] at h1
      rcases r with e | r
      · exact h1
      · cases r with
        | error x => exact h1
        | ok w =>
          dsimp only
          split
          · exact h1.trans (ih s1)
          · exact h1

theorem touch_der (ds : List (D V X)) (n : Nat) (s : St V X) : Der s (touch env ds n s).1 := by
  induction ds generalizing n s with
  | nil => exact .refl s
  | cons d ds ih =>
    cases n with
    | succ n => exact ih n s
    | zero =>
      simp only [touch]
      split
      · exact evalD_der env (readSig_der env ih) d s
      · rename_i m _
        have h1 : Der s (dirty env (touch env ds) m.seen s).1 := by
          unfold dirty
          split
          · exact .refl s
          · exact chk_der ih m.seen s
        rcases hr : dirty env (touch env ds) m.seen s with ⟨s1, r⟩
        rw [hr] at h1
        rcases r with e | b
        · exact h1
        · cases b with
          | false => exact h1
          | true => exact h1.trans (evalD_der env (readSig_der env ih) d s1)

theorem call_der (ds : List (D V X)) (e : Ex V X) (s : St V X) : Der s (call env ds e s).1 :=
  runEx_der (readSig_der env (touch_der env ds)) e s

/-- What code outside the rendering process does to an instance `i` and the state `s`: its events are its own; and if no
    boundary takes the exception of a derived, the instance and the queue of boundary tasks are unchanged. No boundary around
    the code is asked. -/
def Outer {α : Type} (i : α) (s : St V X) (r : Walk V X α) : Prop :=
  ∃ L, r.2.1.log = s.log ++ L ∧ (∀ v ∈ L, v.outer = true) ∧ ((∀ b x, Ev.took b x ∉ L) → r.1 = i ∧ r.2.1.tasks = s.tasks) ∧
    ∀ x, r.2.2 ≠ some (.up x)

omit [Vals V] in
theorem Outer.refl {α : Type} (i : α) (s : St V X) : Outer i s (i, s, none) :=
  ⟨[], by simp, by simp, fun _ => ⟨rfl, rfl⟩, by simp⟩

omit [Vals V] in
/-- Two walks in a row, whose results are put together with `f`. -/
theorem Outer.seq {α β γ : Type} {f : α → β → γ} {i i' : α} {j j' : β} {s s1 s2 : St V X} {e e' : Option (Exn X)}
    (h : Outer i s (i', s1, e)) (h' : Outer j s1 (j', s2, e')) : Outer (f i j) s (f i' j', s2, e') := by
  obtain ⟨L, h1, h2, h3, _⟩ := h
  obtain ⟨M, h4, h5, h6, h11⟩ := h'
  refine ⟨L ++ M, by dsimp only at h1 h4 ⊢; rw [h4, h1, List.append_assoc], ?_, ?_, h11⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h2 v hv
    · exact h5 v hv
  · intro hn
    obtain ⟨h7, h8⟩ := h3 fun b x hb => hn b x (List.mem_append_left _ hb)
    obtain ⟨h9, h10⟩ := h6 fun b x hb => hn b x (List.mem_append_right _ hb)
    dsimp only at h7 h8 h9 h10 ⊢
    exact ⟨by rw [h7, h9], h10.trans h8⟩

omit [Vals V] in
theorem Outer.map {α γ : Type} (f : α → γ) {i : α} {s : St V X} {r : Walk V X α} (h : Outer i s r) :
    Outer (f i) s (f r.1, r.2) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  exact ⟨L, h1, h2, fun hn => ⟨by rw [(h3 hn).1], (h3 hn).2⟩, h4⟩

theorem codeAt_outer (p : Phase) (c : Code) (e : Ex V X) (ds : List (D V X)) (s : St V X) :
    Outer () s ((), codeAt env p c e ds s) := by
  unfold codeAt
  split
  · obtain ⟨h1, L, h2, h3⟩ := call_der env ds e s
    have hL : ∀ v ∈ L, v.outer = true := by
      intro v hv
      have := h3 v hv
      cases v with
      | threw k x bs => cases k <;> simp_all [Ev.der, Ev.outer]
      | _ => simp_all [Ev.der, Ev.outer]
    rcases hr : call env ds e s with ⟨s1, seen, r⟩
    rw [hr] at h1 h2
    match r with
    | .ok v =>
      refine ⟨L ++ [.ran v], by simp only [St.emit]; rw [h2, List.append_assoc], ?_, fun _ => ⟨rfl, h1⟩, by simp⟩
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hL w hw
      · rw [List.mem_singleton.mp hw]; rfl
    | .error (.up x) | .error (.to n x) | .error (.out x) => exact ⟨L, h2, hL, fun _ => ⟨rfl, h1⟩, by simp⟩
  · exact .refl () s

theorem handlerAt_outer (p : Phase) (id : Nat) (on : Option (Ex V X)) (ds : List (D V X)) (s : St V X) :
    Outer () s ((), handlerAt env p id on ds s) := by
  cases on with
  | none => exact .refl () s
  | some e => exact codeAt_outer env p _ e ds s

theorem stepS_outer (c : Code) (S : List (B V)) (its : List (Item V X)) (ds : List (D V X)) (s : St V X) :
    Outer its s (stepS env (.code c) S its ds s) := by
  induction its generalizing ds s with
  | nil => exact .refl [] s
  | cons i its ih =>
    cases i with
    | derived id e => exact (ih _ s).map (Item.derived id e :: ·)
    | pre e seen => simpa [stepS] using (ih ds s).map (Item.pre e seen :: ·)
    | effect e seen => simpa [stepS] using (ih ds s).map (Item.effect e seen :: ·)
    | later id e =>
      have h1 := codeAt_outer env (.code c) (.timer id) e ds s
      simp only [stepS]
      rcases hr : codeAt env (.code c) (.timer id) e ds s with ⟨s1, r⟩
      rw [hr] at h1
      cases r with
      | some x => exact h1.map fun _ => Item.later id e :: its
      | none => exact h1.seq (f := fun _ l => Item.later id e :: l) (ih ds s1)

omit [Vals V] in
theorem guardB_outer {b : B V} {ftbl : List (Cm V X)} {n : Nat} {i : Inst V X} {s : St V X} {r : Walk V X (Inst V X)}
    (h : Outer i s r) : Outer i s (guardB env b ftbl n r) := by
  obtain ⟨i', s1, r⟩ := r
  cases r with
  | none => exact h
  | some e =>
    simp only [guardB]
    cases hc : catches env b n e with
    | none => exact h
    | some x =>
      obtain ⟨L, h1, h2, h3, _⟩ := h
      refine ⟨L ++ [.took b.id x], by simp only [St.take]; dsimp only at h1; rw [h1, List.append_assoc], ?_, ?_, by simp⟩
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; rfl
      · exact fun hn => absurd (List.mem_append_right L (List.mem_singleton.mpr rfl)) (hn b.id x)

mutual
theorem stepN_outer (c : Code) : ∀ (i : Inst V X) (ds : List (D V X)) (S : List (B V)) (s : St V X),
    Outer i s (stepN cfg env (.code c) i ds S s)
  | .none, _, _, s | .lit _ _, _, _, s | .err _ _, _, _, s | .wait, _, _, s => .refl _ s
  | .text id e seen v, _, _, s => by simp only [stepN]; exact .refl _ s
  | .elem id t on ks, ds, S, s => by
    have h1 := handlerAt_outer env (.code c) id on ds s
    simp only [stepN]
    rcases hr : handlerAt env (.code c) id on ds s with ⟨s1, r⟩
    rw [hr] at h1
    cases r with
    | some x => exact h1.map fun _ => Inst.elem id t on ks
    | none => exact h1.seq (f := fun _ l => Inst.elem id t on l) (stepL_outer c ks ds S s1)
  | .ife e seen b0 a b ev ks, ds, S, s => by
    simp only [stepN]
    exact (stepL_outer c ks ds S s).map (Inst.ife e seen b0 a b ev)
  | .comp its ks, ds, S, s => by
    have h1 := stepS_outer env c S its ds s
    simp only [stepN]
    rcases hr : stepS env (.code c) S its ds s with ⟨its', s1, r⟩
    rw [hr] at h1
    cases r with
    | some x => exact h1.map fun l => Inst.comp l ks
    | none => exact h1.seq (f := Inst.comp) (stepL_outer c ks _ S s1)
  | .bnd b ftbl .content main alt, ds, S, s => by
    simp only [stepN]
    exact guardB_outer env ((stepL_outer c main ds (b :: S) s).map fun l => Inst.bnd b ftbl .content l alt)
  | .bnd b ftbl (.failed x) main alt, ds, S, s => by
    simp only [stepN]
    exact guardB_outer env ((stepL_outer c alt ds (b :: S) s).map fun l => Inst.bnd b ftbl (.failed x) main l)
  | .bnd b ftbl (.hold x f) main alt, _, _, s => by simp only [stepN]; exact .refl _ s
  | .bnd b ftbl .pending main alt, ds, S, s => by
    have h1 := stepL_outer c main ds (b :: S) s
    simp only [stepN]
    rcases hr : stepL cfg env (.code c) main ds (b :: S) s with ⟨m, s1, r⟩
    rw [hr] at h1
    cases r with
    | some e => exact guardB_outer env (h1.map fun l => Inst.bnd b ftbl .pending l alt)
    | none => exact h1.seq (f := Inst.bnd b ftbl .pending) (stepL_outer c alt ds S s1)
/-- Code outside the rendering process changes nothing in the instance, unless a boundary takes the exception of a derived. -/
theorem stepL_outer (c : Code) : ∀ (is : List (Inst V X)) (ds : List (D V X)) (S : List (B V)) (s : St V X),
    Outer is s (stepL cfg env (.code c) is ds S s)
  | [], _, _, s => .refl [] s
  | i :: is, ds, S, s => by
    have h1 := stepN_outer c i ds S s
    simp only [stepL]
    rcases hr : stepN cfg env (.code c) i ds S s with ⟨i', s1, r⟩
    rw [hr] at h1
    cases r with
    | some x => exact h1.map (· :: is)
    | none => exact h1.seq (f := List.cons) (stepL_outer c is ds S s1)
end

end SvelteRender.Pkg16SpecialElements11
