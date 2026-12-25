/-
  Annex D.6 (SvelteRender), package 16-special-elements-05: every operation of the machine on the
  graph of a program is a sequence of moves (`Mv`): an assignment of a variable by the program, the
  destruction of an effect (with the teardown of an instance), the creation of an effect, the run
  of an effect with a role of the bindings, the end of the run of an effect of the program, or a
  change of nothing that the invariants of the bindings read.

  These are lemmas about the operations of Annex D.1 (sec-flush, sec-runeffect, sec-destroyeffect,
  sec-createeffect, sec-pauseeffect, sec-resumeeffect): they formalize nothing by themselves. The
  invariants of `Pkg16SpecialElements05Inv.lean` are proved for the moves.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements05

namespace SvelteRender.Pkg16SpecialElements05

open SvelteReactivity

set_option linter.unusedSectionVars false

/-! ## Numbers of cells -/

theorem HProp.n_inj {p q : HProp} (h : p.n = q.n) : p = q := by
  cases p <;> cases q <;> first | rfl | (exact absurd h (by decide))

theorem HProp.n_lt (p : HProp) : p.n < 12 := by cases p <;> decide

/-- Different cells are different sources (sec-reactivity-sources). -/
theorem ix_inj {c d : Cell} : ix c = ix d ↔ c = d := by
  constructor
  · intro h
    unfold ix at h
    have h' : c.code = d.code := by omega
    cases c <;> cases d <;> simp only [Cell.code] at h' <;>
      first
      | rfl
      | (exfalso; omega)
      | (rename_i p q; exact congrArg Cell.prop (HProp.n_inj h'))
      | (rename_i p; have := p.n_lt; omega)
      | (rename_i p _; have := p.n_lt; omega)
      | (rename_i _ p; have := p.n_lt; omega)
      | (rename_i k k'; have hk : k = k' := by omega
         rw [hk])
  · intro h; rw [h]

theorem ix_ne_var (c : Cell) (i : Nat) : ix c ≠ var i := by unfold ix var; omega
theorem var_ne_ix (c : Cell) (i : Nat) : var i ≠ ix c := by unfold ix var; omega
theorem var_inj {i j : Nat} : var i = var j ↔ i = j := by unfold var; omega
theorem ix_odd (c : Cell) : ix c % 2 = 1 := by unfold ix; omega
theorem var_even (i : Nat) : var i % 2 = 0 := by unfold var; omega

/-! ## Functions that read only cells -/

/-- The sources after a function that reads only sources (sec-updatereaction). -/
def rv : Eff W → (Nat → W) → (Nat → W)
  | .done, s => s
  | .read (.src i) k, s => rv (k (s i)) s
  | .read _ _, s => s
  | .readU (.src i) k, s => rv (k (s i)) s
  | .readU _ _, s => s
  | .write i v next, s => rv next (fset s i v)
  | .throw, s => s

/-- A function whose reads are reads of cells, without tracking, and that completes. -/
def Plain : Eff W → Prop
  | .done => True
  | .read _ _ => False
  | .readU s k => (∃ i, s = .src i) ∧ ∀ v, Plain (k v)
  | .write _ _ next => Plain next
  | .throw => False

theorem Writes.mono {V : Type} {R S : Nat → V → Prop} (h : ∀ i v, R i v → S i v) :
    ∀ p : Eff V, Writes R p → Writes S p
  | .done, _ => trivial
  | .read _ k, hp => fun v => Writes.mono h (k v) (hp v)
  | .readU _ k, hp => fun v => Writes.mono h (k v) (hp v)
  | .write i v next, hp => ⟨h i v hp.1, Writes.mono h next hp.2⟩
  | .throw, _ => trivial

theorem Writes.and {V : Type} {R S : Nat → V → Prop} : ∀ p : Eff V, Writes R p → Writes S p →
    Writes (fun i v => R i v ∧ S i v) p
  | .done, _, _ => trivial
  | .read _ k, hp, hq => fun v => Writes.and (k v) (hp v) (hq v)
  | .readU _ k, hp, hq => fun v => Writes.and (k v) (hp v) (hq v)
  | .write _ _ next, hp, hq => ⟨⟨hp.1, hq.1⟩, Writes.and next hp.2 hq.2⟩
  | .throw, _, _ => trivial

/-! ## Set and runs of functions -/

section machine
variable (g : Graph W)

/-- The [[Equals]] of the sources only relates identical values (sec-reactivity-equality). -/
def EqOk : Prop := ∀ i v w, g.srcEquals i v w = true → v = w

theorem set_val (hq : EqOk g) (st : St W) (i : Nat) (v : W) :
    (SvelteReactivity.set g st i v).src.val = fset st.src.val i v := by
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h, hq _ _ _ h]
    funext x; by_cases hx : x = i
    · subst hx; simp
    · rw [fset_ne _ _ hx]
  · rw [set_ne g st i v h]; rfl

/-- `y` reads only variables of the program, none of them in `Z`. -/
def Off (st : St W) (y : Nat) (Z : Nat → Prop) : Prop :=
  ∀ d ∈ st.effDeps y, ∃ j, d.sig = .src (var j) ∧ ¬ Z (var j)

/-- A Set leaves clean an effect that does not read the source (sec-markreactions). -/
theorem set_clean (st : St W) (i : Nat) (v : W) (y : Nat) (hc : st.effStatus y = .clean)
    (hd : ∀ d ∈ st.effDeps y, ∃ j, d.sig = .src j ∧ j ≠ i) :
    (SvelteReactivity.set g st i v).effStatus y = .clean := by
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h]; exact hc
  · rw [set_ne g st i v h]
    have ha : affEff (bump st i v) (.src i) y = false := by
      cases ha : affEff (bump st i v) (.src i) y with
      | false => rfl
      | true =>
        obtain ⟨d, hdm, hds⟩ := affEff_dependsOn ha
        obtain ⟨j, hj, hji⟩ := hd d hdm
        rcases hds with hds | ⟨j', hj', _⟩
        · rw [hj] at hds; exact absurd (Sig.src.inj hds) hji
        · rw [hj] at hj'; cases hj'
    show (if y < g.nEff then markStatus (affEff (bump st i v) (.src i) y)
        (directEff (bump st i v) (.src i) y) (st.effStatus y) else st.effStatus y) = .clean
    rw [ha]; simp [markStatus, hc]

theorem set_ver_ne (st : St W) (i j : Nat) (v : W) (h : j ≠ i) :
    (SvelteReactivity.set g st i v).src.ver j = st.src.ver j := (set_ds g st i v).2.2.2.2.2.2.1 j h

/-- What the run of a function whose writes are in `R` leaves unchanged. -/
structure Frm (R : Nat → W → Prop) (a b : St W) : Prop where
  life : b.life = a.life
  deps : b.effDeps = a.effDeps
  ran : b.effRan = a.effRan
  fail : b.failed = a.failed
  ver : ∀ j, (∀ v, ¬ R j v) → b.src.ver j = a.src.ver j
  clean : ∀ y, a.effStatus y = .clean → (∀ d ∈ a.effDeps y, ∃ j, d.sig = .src j ∧ ∀ v, ¬ R j v) →
    b.effStatus y = .clean

theorem Frm.refl (R : Nat → W → Prop) (a : St W) : Frm R a a :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h _ => h⟩

theorem Frm.trans {R : Nat → W → Prop} {a b c : St W} (h : Frm R a b) (k : Frm R b c) : Frm R a c :=
  ⟨k.life.trans h.life, k.deps.trans h.deps, k.ran.trans h.ran, k.fail.trans h.fail,
    fun j hj => (k.ver j hj).trans (h.ver j hj),
    fun y hy hd => k.clean y (h.clean y hy hd) (by rw [h.deps]; exact hd)⟩

theorem set_frm {R : Nat → W → Prop} (st : St W) (i : Nat) (v : W) (hR : R i v) :
    Frm R st (SvelteReactivity.set g st i v) := by
  obtain ⟨_, _, _, _, _, _, _, l8, l9⟩ := set_life g st i v
  refine ⟨set_life' g st i v, l9, l8, set_failed g st i v, fun j hj => set_ver_ne g st i j v ?_,
    fun y hy hd => set_clean g st i v y hy fun d hm => ?_⟩
  · intro h; subst h; exact hj v hR
  · obtain ⟨j, h1, h2⟩ := hd d hm
    exact ⟨j, h1, fun h => by subst h; exact h2 v hR⟩

theorem setBy_frm {R : Nat → W → Prop} (e : Nat) (st : St W) (i : Nat) (v : W) (hR : R i v) :
    Frm R st (setBy g e st i v) := by
  have h := set_frm g st i v hR
  refine ⟨h.life, h.deps, h.ran, h.fail, h.ver, fun y hy hd => ?_⟩
  by_cases hye : y = e
  · subst hye; rw [setBy_status]; exact hy
  · rw [setBy_status_ne g hye]; exact h.clean y hy hd

/-- The run of the function of `e` (step 6 of sec-updatereaction). -/
theorem exec_frm {R : Nat → W → Prop} (e : Nat) : ∀ (p : Eff W), Writes R p →
    ∀ (acc : List (Dep W)) (ws : List Nat) (st : St W),
    Frm R st (execEff g e p acc ws st).1 ∧
      (execEff g e p acc ws st).1.effStatus e = st.effStatus e ∧
      ∀ i ∈ (execEff g e p acc ws st).2.2, i ∈ ws ∨ ∃ v, R i v
  | .done, _, _, _, st => ⟨Frm.refl R st, rfl, fun _ h => .inl h⟩
  | .throw, _, _, _, _ => ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h _ => h⟩, rfl, fun _ h => .inl h⟩
  | .read s k, h, acc, ws, st => by
    simp only [execEff]
    obtain ⟨a, b, c⟩ := exec_frm e (k (getEff g st.src [sigs acc ++ [s]] s st.ds).2) (h _)
      (record acc s (curVer st.src (getEff g st.src [sigs acc ++ [s]] s st.ds).1 s)
        (getEff g st.src [sigs acc ++ [s]] s st.ds).2) ws
      { st with ds := (getEff g st.src [sigs acc ++ [s]] s st.ds).1 }
    exact ⟨⟨a.life, a.deps, a.ran, a.fail, a.ver, a.clean⟩, b, c⟩
  | .readU s k, h, acc, ws, st => by
    simp only [execEff]
    obtain ⟨a, b, c⟩ := exec_frm e (k (getU g st.src [sigs acc] s st.ds).2) (h _) acc ws
      { st with ds := (getU g st.src [sigs acc] s st.ds).1 }
    exact ⟨⟨a.life, a.deps, a.ran, a.fail, a.ver, a.clean⟩, b, c⟩
  | .write i v next, h, acc, ws, st => by
    simp only [execEff]
    obtain ⟨a, b, c⟩ := exec_frm e next h.2 acc
      (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean
        then ws ++ [i] else ws) (setBy g e st i v)
    refine ⟨(setBy_frm g e st i v h.1).trans a, b.trans (setBy_status g e st i v), fun j hj => ?_⟩
    rcases c j hj with hj' | hj'
    · split at hj'
      · rcases List.mem_append.mp hj' with h' | h'
        · exact .inl h'
        · rw [List.mem_singleton] at h'; subst h'; exact .inr ⟨v, h.1⟩
      · exact .inl hj'
    · exact .inr hj'

/-- The run of a plain function: the sources, the reads and no exception. -/
theorem exec_plain (hq : EqOk g) (e : Nat) : ∀ (p : Eff W), Plain p →
    ∀ (acc : List (Dep W)) (ws : List Nat) (st : St W),
    (execEff g e p acc ws st).1.src.val = rv p st.src.val ∧ (execEff g e p acc ws st).2.1 = acc ∧
      (execEff g e p acc ws st).1.exc = st.exc
  | .done, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | .readU s k, h, acc, ws, st => by
    obtain ⟨⟨i, rfl⟩, hk⟩ := h
    simp only [execEff, getU, rv]
    exact exec_plain hq e _ (hk _) acc ws st
  | .write i v next, h, acc, ws, st => by
    simp only [execEff, rv]
    obtain ⟨a, b, c⟩ := exec_plain hq e next h acc
      (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean
        then ws ++ [i] else ws) (setBy g e st i v)
    refine ⟨a.trans ?_, b, c.trans (setBy_exc g e st i v)⟩
    rw [setBy_src, set_val g hq]

/-- A call of a teardown (step 4 of sec-runteardown). -/
theorem runTd_frm {R : Nat → W → Prop} : ∀ (p : Eff W), Writes R p → ∀ (st : St W), Frm R st (runTd g p st)
  | .done, _, st => Frm.refl R st
  | .throw, _, st => Frm.refl R st
  | .read s k, h, st => by simp only [runTd]; exact runTd_frm _ (h _) st
  | .readU s k, h, st => by simp only [runTd]; exact runTd_frm _ (h _) st
  | .write i v next, h, st => by
    simp only [runTd]
    have a := set_frm g st i v h.1
    have b := runTd_frm next h.2 { SvelteReactivity.set g st i v with tview := fset (SvelteReactivity.set g st i v).tview i none }
    exact a.trans ⟨b.life, b.deps, b.ran, b.fail, b.ver, b.clean⟩

/-- An effect that is not clean stays so when a teardown runs (sec-markreactions). -/
theorem set_nonclean (st : St W) (i : Nat) (v : W) (y : Nat) (h : st.effStatus y ≠ .clean) :
    (SvelteReactivity.set g st i v).effStatus y ≠ .clean := by
  by_cases hc : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hc]; exact h
  · rw [set_ne g st i v hc]
    show (if y < g.nEff then markStatus (affEff (bump st i v) (.src i) y)
        (directEff (bump st i v) (.src i) y) (st.effStatus y) else st.effStatus y) ≠ .clean
    split
    · unfold markStatus; split
      · split
        · simp
        · split <;> simp
      · exact h
    · exact h

/-- UpdateReaction of `e` when nothing that it read is written by its run: no self-invalidation and
    no version that changed (steps 7.c and 7.d of sec-updatereaction). -/
theorem runEff_quiet (hv : g.variant = .spec) (e : Nat) (st s3 : St W) (acc : List (Dep W)) (ws : List Nat)
    (hr : execEff g e (g.eff e) [] [] (runStart e st) = (s3, acc, ws)) (hx : s3.exc = false)
    (hd : ∀ d ∈ acc, ∃ i, d.sig = .src i ∧ i ∉ ws ∧ s3.src.ver i = d.ver) :
    runEff g e st = { commitEff g e acc s3 with
      log := (commitEff g e acc s3).log ++ [e], failed := (commitEff g e acc s3).failed.filter (· ≠ e) } := by
  have hde : (commitEff g e acc s3).effDeps e = acc := by simp [commitEff, commitVers, hv]
  have hsi : ∀ ws' : List Nat, (∀ i ∈ ws', i ∈ ws) → selfInval e ws' (commitEff g e acc s3) = commitEff g e acc s3 := by
    intro ws' hw
    unfold selfInval
    refine foldl_induct (I := fun a => a = commitEff g e acc s3) _ _ rfl (fun b i hi hb => ?_)
    subst hb
    have no : ∀ d ∈ (commitEff g e acc s3).effDeps e, d.sig ≠ .src i ∧ ∀ j, d.sig ≠ .der j := by
      intro d hm; rw [hde] at hm
      obtain ⟨j, h1, h2, _⟩ := hd d hm
      rw [h1]; exact ⟨fun h => h2 (by cases h; exact hw _ hi), fun _ h => by cases h⟩
    have h1 : directEff (commitEff g e acc s3) (.src i) e = false := by
      cases h : directEff (commitEff g e acc s3) (.src i) e with
      | false => rfl
      | true =>
        simp only [directEff, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨d, hm, h', _⟩ := h
        exact absurd h' (no d hm).1
    have h2 : affEff (commitEff g e acc s3) (.src i) e = false := by
      cases h : affEff (commitEff g e acc s3) (.src i) e with
      | false => rfl
      | true =>
        obtain ⟨d, hm, h'⟩ := affEff_dependsOn h
        rcases h' with h' | ⟨j, h', _⟩
        · exact absurd h' (no d hm).1
        · exact absurd h' ((no d hm).2 j)
    unfold siStep; rw [h1, h2]; simp
  have hs : selfInvalIf e acc ws (commitEff g e acc s3) = commitEff g e acc s3 := by
    unfold selfInvalIf; split
    · exact hsi ws (fun _ h => h)
    · rfl
  have hst : staleDeps (commitEff g e acc s3) e = false := by
    cases h : staleDeps (commitEff g e acc s3) e with
    | false => rfl
    | true =>
      simp only [staleDeps, List.any_eq_true, hde] at h
      obtain ⟨d, hm, h'⟩ := h
      obtain ⟨j, h1, _, h3⟩ := hd d hm
      rw [h1] at h'
      simp only [curVer, bne_iff_ne] at h'
      exact absurd h3 h'
  unfold runEff
  rw [hr]
  simp only [hx, Bool.false_eq_true, ite_false, hs]
  unfold recheck
  simp only [hst, Bool.false_eq_true, and_false, ite_false]

end machine

/-! ## Moves -/

section
variable (A : App)

/-- The creations of effects so far, in order (sec-createeffect). -/
def cr (st : St W) : List Event := st.ev.filter (fun x => match x with
  | .create _ => true
  | _ => false)

theorem cr_of_life {a b : St W} (h : b.life = a.life) : cr b = cr a := by
  have h' : b.ev = a.ev := congrArg (fun x => x.2.2.2.2.2.2) h
  unfold cr; rw [h']

theorem td_of_life {a b : St W} (h : b.life = a.life) : b.td = a.td := congrArg (fun x => x.2.2.2.2.1) h

/-- The fields of the effects that do not satisfy `X` are the same; no effect is newly suspended. -/
structure Oth (a b : St W) (X : Nat → Prop) : Prop where
  deps : ∀ y, ¬ X y → b.effDeps y = a.effDeps y
  ran : ∀ y, ¬ X y → b.effRan y = a.effRan y
  td : ∀ y, ¬ X y → b.td y = a.td y
  fail : ∀ y, ¬ X y → y ∈ b.failed → y ∈ a.failed
  susp : ∀ y, b.susp y = true → a.susp y = true

/-- The variables that the function of an effect with a role assigns. -/
def Asg (e j : Nat) : Prop :=
  match A.role e with
  | .usr k => j = var (A.b k).x
  | .elem => ∃ k, k < A.nB ∧ (A.b k).inst = e ∧ (A.b k).p.isScroll = false ∧ j = var (A.b k).x
  | _ => False

/-- The reads, with tracking, of the function of an effect with a role. -/
def tracked (e : Nat) (s : Nat → W) : List (Sig × W) :=
  match A.role e with
  | .scr k => [(.src (var (A.b k).x), s (var (A.b k).x))]
  | .txt _ i => [(.src (var i), s (var i))]
  | _ => []

/-- The sources when the function of `e` starts: an instance that runs again has removed its
    listeners (step 4 of sec-runeffect). -/
def before (e : Nat) (a : St W) : Nat → W :=
  if A.role e = .elem ∧ (a.td e).isSome = true then rv (removeAll (A.own e)) a.src.val else a.src.val

/-- A move of the machine; `Q` is what the program may write. -/
inductive Mv (Q : Nat → W → Prop) (a b : St W) : Prop
  | same : b.src.val = a.src.val → b.dead = a.dead → cr b = cr a → Oth a b (fun _ => False) →
      (∀ y, a.effStatus y = .clean → b.effStatus y = .clean) → Mv Q a b
  | uset (i : Nat) (v : W) : i % 2 = 0 → Q i v → b.src.val = fset a.src.val i v → b.dead = a.dead →
      cr b = cr a → Oth a b (fun _ => False) →
      (∀ y, a.effStatus y = .clean → Off a y (· = i) → b.effStatus y = .clean) → Mv Q a b
  | kill (e : Nat) : b.src.val = before A e a → b.dead = fset a.dead e true → cr b = cr a →
      Oth a b (· = e) → b.effDeps e = a.effDeps e → b.effRan e = a.effRan e →
      (e ∈ b.failed → e ∈ a.failed) → b.td e = none →
      (∀ y, a.effStatus y = .clean → Off a y (fun _ => False) → b.effStatus y = .clean) → Mv Q a b
  | fresh (e : Nat) : a.dead e = true →
      (∀ k, k < A.nB → (A.b k).p.isScroll = true → e = (A.b k).r → a.src.val (ix (.first k)) = flag true) →
      b.src.val = a.src.val → b.dead = fset a.dead e false →
      cr b = cr a ++ [.create e] → Oth a b (· = e) → b.effDeps e = [] → b.effRan e = false →
      b.td e = none → e ∉ b.failed →
      (∀ y, y ≠ e → a.effStatus y = .clean → b.effStatus y = .clean) → Mv Q a b
  | role (e : Nat) : A.role e ≠ .prog → a.dead e = false →
      (A.role e ≠ .elem → a.effStatus e ≠ .clean) →
      (∀ k, k < A.nB → (A.b k).p.isScroll = true → (A.b k).inst = e →
        a.dead (A.b k).r = true ∧ a.dead (A.b k).u = true) →
      b.src.val = rv (A.graph.eff e) (before A e a) → b.dead = a.dead → cr b = cr a →
      Oth a b (· = e) → (b.effDeps e).map (fun d => (d.sig, d.val)) = tracked A e (before A e a) →
      b.effRan e = true → b.td e = (if A.role e = .elem then some (removeAll (A.own e)) else none) →
      e ∉ b.failed → b.effStatus e = .clean →
      (∀ y, y ≠ e → a.effStatus y = .clean → Off a y (Asg A e) → b.effStatus y = .clean) → Mv Q a b
  | prun (e : Nat) : A.role e = .prog → b.src.val = a.src.val → b.dead = a.dead → cr b = cr a →
      Oth a b (· = e) → (∀ y, y ≠ e → a.effStatus y = .clean → b.effStatus y = .clean) → Mv Q a b

/-- A sequence of moves. -/
inductive Steps (Q : Nat → W → Prop) : St W → St W → Prop
  | refl (a : St W) : Steps Q a a
  | tail {a b c : St W} : Steps Q a b → Mv A Q b c → Steps Q a c

variable {A}

theorem Steps.trans {Q : Nat → W → Prop} {a b c : St W} (h : Steps A Q a b) (k : Steps A Q b c) :
    Steps A Q a c := by
  induction k with
  | refl => exact h
  | tail _ m ih => exact .tail ih m

/-- A property that every move keeps is kept by a sequence of moves. -/
theorem Steps.keep {Q : Nat → W → Prop} {I : St W → Prop} (h : ∀ a b, Mv A Q a b → I a → I b)
    {a b : St W} (s : Steps A Q a b) (ha : I a) : I b := by
  induction s with
  | refl => exact ha
  | tail _ m ih => exact h _ _ m ih

variable (A)

/-- The stored teardowns are those of the graph (sec-runteardown). -/
def Td (Q : Nat → W → Prop) (st : St W) : Prop := ∀ e p, st.td e = some p →
  match A.role e with
  | .prog => Writes (fun i v => i % 2 = 0 ∧ Q i v) p
  | .elem => p = removeAll (A.own e)
  | _ => False

/-- An operation is a sequence of moves. -/
def Go (Q : Nat → W → Prop) (a b : St W) : Prop := Td A Q a → Steps A Q a b ∧ Td A Q b

variable {A}

theorem Go.refl (Q : Nat → W → Prop) (a : St W) : Go A Q a a := fun h => ⟨.refl a, h⟩

theorem Go.trans {Q : Nat → W → Prop} {a b c : St W} (h : Go A Q a b) (k : Go A Q b c) : Go A Q a c :=
  fun t => let ⟨s1, t1⟩ := h t; let ⟨s2, t2⟩ := k t1; ⟨s1.trans s2, t2⟩

theorem Go.foldl {Q : Nat → W → Prop} {α : Type} (f : St W → α → St W) : ∀ (l : List α) (st : St W),
    (∀ a x, x ∈ l → Go A Q a (f a x)) → Go A Q st (l.foldl f st)
  | [], st, _ => Go.refl Q st
  | x :: l, st, h => (h st x (List.mem_cons_self ..)).trans
      (Go.foldl f l _ (fun a y hy => h a y (List.mem_cons_of_mem _ hy)))

theorem Oth.all {a b : St W} (h1 : b.effDeps = a.effDeps) (h2 : b.effRan = a.effRan) (h3 : b.td = a.td)
    (h4 : b.failed = a.failed) (h5 : b.susp = a.susp) (X : Nat → Prop) : Oth a b X :=
  ⟨fun _ _ => by rw [h1], fun _ _ => by rw [h2], fun _ _ => by rw [h3], fun _ _ h => by rw [← h4]; exact h,
    fun y h => by rw [← h5]; exact h⟩

/-- An operation that only changes the schedule, the deriveds, the batch or the like. -/
theorem Go.same {Q : Nat → W → Prop} {a b : St W} (h0 : b.src = a.src) (hd : b.dead = a.dead) (he : b.ev = a.ev)
    (h1 : b.effDeps = a.effDeps) (h2 : b.effRan = a.effRan) (h3 : b.td = a.td)
    (h4 : b.failed = a.failed) (h5 : b.susp = a.susp)
    (hc : ∀ y, a.effStatus y = .clean → b.effStatus y = .clean) : Go A Q a b := fun t =>
  ⟨.tail (.refl a) (.same (by rw [h0]) hd (by unfold cr; rw [he]) (Oth.all h1 h2 h3 h4 h5 _) hc),
    fun e p hp => t e p (by rw [← h3]; exact hp)⟩

/-- An operation after a change of the schedule or the like. -/
theorem Go.pre {Q : Nat → W → Prop} {a b c : St W} (k : Go A Q b c) (h0 : b.src = a.src) (hd : b.dead = a.dead)
    (he : b.ev = a.ev) (h1 : b.effDeps = a.effDeps) (h2 : b.effRan = a.effRan) (h3 : b.td = a.td)
    (h4 : b.failed = a.failed) (h5 : b.susp = a.susp)
    (hc : ∀ y, a.effStatus y = .clean → b.effStatus y = .clean) : Go A Q a c :=
  (Go.same h0 hd he h1 h2 h3 h4 h5 hc).trans k

/-- An operation before a change of the schedule or the like. -/
theorem Go.post {Q : Nat → W → Prop} {a b c : St W} (k : Go A Q a b) (h0 : c.src = b.src) (hd : c.dead = b.dead)
    (he : c.ev = b.ev) (h1 : c.effDeps = b.effDeps) (h2 : c.effRan = b.effRan) (h3 : c.td = b.td)
    (h4 : c.failed = b.failed) (h5 : c.susp = b.susp)
    (hc : ∀ y, b.effStatus y = .clean → c.effStatus y = .clean) : Go A Q a c :=
  k.trans (Go.same h0 hd he h1 h2 h3 h4 h5 hc)

/-! ## The functions of the bindings -/

variable (A)

theorem setupAll_plain : ∀ ks, Plain (setupAll A ks)
  | [] => trivial
  | k :: ks => by
    unfold setupAll; split
    · exact setupAll_plain ks
    · exact ⟨⟨_, rfl⟩, fun _ => setupAll_plain ks⟩

theorem removeAll_plain : ∀ ks, Plain (removeAll ks)
  | [] => trivial
  | _ :: ks => removeAll_plain ks

/-- A cell, or a variable that the effect `e` assigns. -/
def Rw (e i : Nat) (_ : W) : Prop := i % 2 = 1 ∨ Asg A e i

theorem removeAll_writes (R : Nat → W → Prop) (h : ∀ c v, R (ix c) v) : ∀ ks, Writes R (removeAll ks)
  | [] => trivial
  | _ :: ks => ⟨h _ _, removeAll_writes R h ks⟩

theorem mem_own {e k : Nat} : k ∈ A.own e ↔ k < A.nB ∧ (A.b k).inst = e := by
  simp [App.own, List.mem_filter]

theorem setupAll_writes (e : Nat) (he : A.role e = .elem) : ∀ ks, (∀ k ∈ ks, k ∈ A.own e) →
    Writes (Rw A e) (setupAll A ks)
  | [], _ => trivial
  | k :: ks, h => by
    have ih := setupAll_writes e he ks (fun k hk => h k (List.mem_cons_of_mem _ hk))
    obtain ⟨h1, h2⟩ := (mem_own A).mp (h k (List.mem_cons_self ..))
    unfold setupAll; split
    · exact ⟨.inl (ix_odd _), .inl (ix_odd _), .inl (ix_odd _), ih⟩
    · rename_i hs
      exact fun v => ⟨.inr (by unfold Asg; rw [he]; exact ⟨k, h1, h2, by simpa using hs, rfl⟩),
        .inl (ix_odd _), ih⟩

/-- What the function of an effect with a role is: it is plain after at most one tracked read of a
    variable, and it only writes cells and the variables of its bindings. -/
theorem role_eff (e : Nat) (he : A.role e ≠ .prog) :
    Writes (Rw A e) (A.graph.eff e) ∧ (Plain (A.graph.eff e) ∧ (∀ s, tracked A e s = []) ∨
      ∃ i k, A.graph.eff e = .read (.src (var i)) k ∧ (∀ v, Plain (k v)) ∧ (∀ s, tracked A e s = [(.src (var i), s (var i))]) ∧
        ∀ j, ¬ Asg A e j) := by
  cases hr : A.role e with
  | prog => exact absurd hr he
  | elem =>
    simp only [App.graph, hr]
    exact ⟨setupAll_writes A e hr _ (fun _ h => h), .inl ⟨setupAll_plain A _, by simp [tracked, hr]⟩⟩
  | scr k =>
    simp only [App.graph, hr]
    refine ⟨fun v f => ?_, .inr ⟨(A.b k).x, _, rfl, fun v => ⟨⟨_, rfl⟩, fun f => ?_⟩, by simp [tracked, hr],
      by simp [Asg, hr]⟩⟩
    · dsimp only; split
      · exact ⟨.inl (ix_odd _), trivial⟩
      · intro s; dsimp only; split
        · trivial
        · exact fun _ _ _ _ => ⟨.inl (ix_odd _), .inl (ix_odd _), .inl (ix_odd _), .inl (ix_odd _),
            .inl (ix_odd _), trivial⟩
    · dsimp only; split
      · trivial
      · refine ⟨⟨_, rfl⟩, fun s => ?_⟩
        dsimp only; split
        · trivial
        · exact ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => trivial⟩⟩⟩⟩
  | usr k =>
    simp only [App.graph, hr]
    refine ⟨fun _ _ _ => ⟨.inl (ix_odd _), .inl (ix_odd _), .inl (ix_odd _), .inr (by simp [Asg, hr]), trivial⟩,
      .inl ⟨⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => trivial⟩⟩⟩, by simp [tracked, hr]⟩⟩
  | txt j i =>
    simp only [App.graph, hr]
    exact ⟨fun _ => ⟨.inl (ix_odd _), trivial⟩, .inr ⟨i, _, rfl, fun _ => trivial, by simp [tracked, hr],
      by simp [Asg, hr]⟩⟩

end

/-! ## The sources after the functions of the bindings -/

section values
variable (A : App)

theorem rv_remove_ne (i : Nat) : ∀ (ks : List Nat) (s : Nat → W), (∀ k ∈ ks, i ≠ ix (.lis k)) →
    rv (removeAll ks) s i = s i
  | [], _, _ => rfl
  | k :: ks, s, h => by
    simp only [removeAll, rv]
    rw [rv_remove_ne i ks _ (fun k hk => h k (List.mem_cons_of_mem _ hk)), fset_ne _ _ (h k (List.mem_cons_self ..))]

theorem rv_remove_lis (k : Nat) : ∀ (ks : List Nat) (s : Nat → W), k ∈ ks →
    rv (removeAll ks) s (ix (.lis k)) = flag false
  | k' :: ks, s, h => by
    simp only [removeAll, rv]
    by_cases hk : k ∈ ks
    · exact rv_remove_lis k ks _ hk
    · rw [rv_remove_ne _ ks _ (fun j hj h' => hk (by have := ix_inj.mp h'; cases this; exact hj))]
      rcases List.mem_cons.mp h with h' | h'
      · subst h'; simp
      · exact absurd h' hk

/-- The sources that the setup of the bindings `ks` writes. -/
def SetupW (ks : List Nat) (i : Nat) : Prop := ∃ k ∈ ks, i = ix (.lis k) ∨
  ((A.b k).p.isScroll = true ∧ (i = ix (.first k) ∨ i = ix (.scr k))) ∨
  ((A.b k).p.isScroll = false ∧ i = var (A.b k).x)

theorem rv_setup_ne (i : Nat) : ∀ (ks : List Nat) (s : Nat → W), ¬ SetupW A ks i →
    rv (setupAll A ks) s i = s i
  | [], _, _ => rfl
  | k :: ks, s, h => by
    have h1 : ¬ SetupW A ks i := fun ⟨j, hj, h'⟩ => h ⟨j, List.mem_cons_of_mem _ hj, h'⟩
    have h2 : i ≠ ix (.lis k) := fun h' => h ⟨k, List.mem_cons_self .., .inl h'⟩
    unfold setupAll
    split
    · rename_i hs
      simp only [rv]
      rw [rv_setup_ne i ks _ h1, fset_ne _ _ h2,
        fset_ne _ _ (fun h' => h ⟨k, List.mem_cons_self .., .inr (.inl ⟨hs, .inr h'⟩)⟩),
        fset_ne _ _ (fun h' => h ⟨k, List.mem_cons_self .., .inr (.inl ⟨hs, .inl h'⟩)⟩)]
    · rename_i hs
      simp only [rv]
      rw [rv_setup_ne i ks _ h1, fset_ne _ _ h2,
        fset_ne _ _ (fun h' => h ⟨k, List.mem_cons_self .., .inr (.inr ⟨by simpa using hs, h'⟩)⟩)]

theorem rv_setup_lis (k : Nat) : ∀ (ks : List Nat) (s : Nat → W), k ∈ ks →
    rv (setupAll A ks) s (ix (.lis k)) = flag true
  | k' :: ks, s, h => by
    by_cases hk : k ∈ ks
    · unfold setupAll; split <;> exact rv_setup_lis k ks _ hk
    · rcases List.mem_cons.mp h with h' | h'
      · subst h'
        have hn : ¬ SetupW A ks (ix (.lis k)) := by
          rintro ⟨j, hj, h' | ⟨_, h' | h'⟩ | ⟨_, h'⟩⟩
          · have := ix_inj.mp h'; cases this; exact hk hj
          · have := ix_inj.mp h'; cases this
          · have := ix_inj.mp h'; cases this
          · exact ix_ne_var _ _ h'
        unfold setupAll; split <;> (simp only [rv]; rw [rv_setup_ne A _ ks _ hn]; simp)
      · exact absurd h' hk

theorem rv_setup_scroll (k : Nat) (hs : (A.b k).p.isScroll = true) : ∀ (ks : List Nat) (s : Nat → W), k ∈ ks →
    rv (setupAll A ks) s (ix (.first k)) = flag true ∧ rv (setupAll A ks) s (ix (.scr k)) = flag false
  | k' :: ks, s, h => by
    by_cases hk : k ∈ ks
    · unfold setupAll; split <;> exact rv_setup_scroll k hs ks _ hk
    · rcases List.mem_cons.mp h with h' | h'
      · subst h'
        have hn : ¬ SetupW A ks (ix (.first k)) := by
          rintro ⟨j, hj, h' | ⟨_, h' | h'⟩ | ⟨_, h'⟩⟩
          · have := ix_inj.mp h'; cases this
          · have := ix_inj.mp h'; cases this; exact hk hj
          · have := ix_inj.mp h'; cases this
          · exact ix_ne_var _ _ h'
        have hn' : ¬ SetupW A ks (ix (.scr k)) := by
          rintro ⟨j, hj, h' | ⟨_, h' | h'⟩ | ⟨_, h'⟩⟩
          · have := ix_inj.mp h'; cases this
          · have := ix_inj.mp h'; cases this
          · have := ix_inj.mp h'; cases this; exact hk hj
          · exact ix_ne_var _ _ h'
        unfold setupAll; rw [hs]; simp only [ite_true, rv]
        rw [rv_setup_ne A _ ks _ hn, rv_setup_ne A _ ks _ hn']
        simp [fset_apply, ix_inj]
      · exact absurd h' hk

/-- The setup assigns to the variable of a read-only binding its property (step 4.a of
    sec-createwindowbinding). -/
theorem rv_setup_var (k : Nat) (hs : (A.b k).p.isScroll = false) : ∀ (ks : List Nat) (s : Nat → W), k ∈ ks →
    (∀ j ∈ ks, (A.b j).x = (A.b k).x → j = k) →
    rv (setupAll A ks) s (var (A.b k).x) = s (ix (.prop (A.b k).p))
  | k' :: ks, s, h, hi => by
    have hi' : ∀ j ∈ ks, (A.b j).x = (A.b k).x → j = k := fun j hj => hi j (List.mem_cons_of_mem _ hj)
    by_cases hk : k ∈ ks
    · unfold setupAll
      split
      · simp only [rv]; rw [rv_setup_var k hs ks _ hk hi']; simp [fset_apply, ix_inj]
      · simp only [rv]; rw [rv_setup_var k hs ks _ hk hi']
        rw [fset_ne _ _ (by rw [Ne, ix_inj]; simp), fset_ne _ _ (ix_ne_var _ _)]
    · rcases List.mem_cons.mp h with h' | h'
      · subst h'
        have hn : ¬ SetupW A ks (var (A.b k).x) := by
          rintro ⟨j, hj, h' | ⟨_, h' | h'⟩ | ⟨_, h'⟩⟩
          · exact var_ne_ix _ _ h'
          · exact var_ne_ix _ _ h'
          · exact var_ne_ix _ _ h'
          · have := hi' j hj (var_inj.mp h').symm; subst this; exact hk hj
        unfold setupAll; rw [hs]; simp only [Bool.false_eq_true, ite_false, rv]
        rw [rv_setup_ne A _ ks _ hn, fset_ne _ _ (var_ne_ix _ _)]; simp
      · exact absurd h' hk

/-- The sources when the binding `k` calls `scrollTo` (step 7 of sec-createwindowbinding). -/
def scrolled (k : Nat) (s : Nat → W) : Nat → W :=
  let args := scrollArgs (A.b k).p (s (var (A.b k).x)).v (s (ix (.prop .scrollX))).v (s (ix (.prop .scrollY))).v
  let pos := A.land ((s (ix (.prop .scrollX))).v, (s (ix (.prop .scrollY))).v) args
  fset (fset (fset (fset (fset s (ix (.scr k)) (flag true)) (ix (.tim k)) (.time ((s (ix .now)).t + A.busy)))
    (ix .hist) (.hist ((s (ix .hist)).h ++ [.call k (s (ix .now)).t args.1 args.2])))
    (ix (.prop .scrollX)) (.val pos.1)) (ix (.prop .scrollY)) (.val pos.2)

theorem rv_scr (k : Nat) (s : Nat → W) : rv (scrEff A k) s =
    if s (ix (.first k)) = flag true then fset s (ix (.first k)) (flag false)
    else if s (ix (.scr k)) = flag true ∨ (s (var (A.b k).x)).v.nullish = true then s
    else scrolled A k s := by
  unfold scrEff
  simp only [rv]
  split
  · rfl
  · show rv (if _ then _ else _) s = _
    split
    · rfl
    · rfl

/-- The sources after `update()` of a scroll binding (step 6 of sec-createwindowbinding). -/
theorem rv_usr (k : Nat) (s : Nat → W) : rv (usrEff A k) s =
    fset (fset (fset (fset s (ix (.scr k)) (flag true)) (ix (.tim k)) (.time ((s (ix .now)).t + A.busy)))
      (ix .hist) (.hist ((s (ix .hist)).h ++ [.read k (s (ix .now)).t (s (ix (.prop (A.b k).p))).v])))
      (var (A.b k).x) (s (ix (.prop (A.b k).p))) := rfl

theorem rv_txt (j i : Nat) (s : Nat → W) :
    rv (txtEff j i) s = fset s (ix (.txt j)) (.val (.str (s (var i)).v.text)) := rfl

theorem before_ne (e : Nat) (a : St W) (i : Nat) (h : ∀ k, k < A.nB → (A.b k).inst = e → i ≠ ix (.lis k)) :
    before A e a i = a.src.val i := by
  unfold before
  split
  · exact rv_remove_ne i _ _ (fun k hk => let ⟨h1, h2⟩ := (mem_own A).mp hk; h k h1 h2)
  · rfl

end values

/-! ## The first run of the effect of step 7 -/

/-- How often the effect `x` was created. -/
def cnt (x : Nat) (st : St W) : Nat := ((cr st).filter (fun ev => decide (ev = .create x))).length

theorem cnt_of_cr {x : Nat} {a b : St W} (h : cr b = cr a) : cnt x b = cnt x a := by unfold cnt; rw [h]

theorem cnt_create {x e : Nat} {a b : St W} (h : cr b = cr a ++ [.create e]) :
    cnt x b = cnt x a + if e = x then 1 else 0 := by
  unfold cnt; rw [h, List.filter_append, List.length_append]
  by_cases he : e = x
  · subst he; simp
  · simp [he]

/-- The effect of step 7 of the binding `k` does not exist, and `first` is set. -/
def Pend (A : App) (k : Nat) (st : St W) : Prop :=
  cel st (.first k) = flag true ∧ st.dead (A.b k).r = true

theorem before_first (A : App) (e k : Nat) (a : St W) : before A e a (ix (.first k)) = cel a (.first k) :=
  before_ne A e a _ (fun j _ _ h => by have := ix_inj.mp h; cases this)

section
variable {A : App} (hw : A.WF)
include hw

/-- While the effect of step 7 is not created, `first` stays set. -/
theorem pend_mv {Q : Nat → W → Prop} (k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = true) (n : Nat)
    {a b : St W} (m : Mv A Q a b) (h : (Pend A k a ∧ cnt (A.b k).r a = n) ∨ n < cnt (A.b k).r a) :
    (Pend A k b ∧ cnt (A.b k).r b = n) ∨ n < cnt (A.b k).r b := by
  have key : cr b = cr a → (Pend A k a → Pend A k b) →
      (Pend A k b ∧ cnt (A.b k).r b = n) ∨ n < cnt (A.b k).r b := by
    intro hc hp
    rcases h with ⟨h1, h2⟩ | h
    · exact .inl ⟨hp h1, by rw [cnt_of_cr hc]; exact h2⟩
    · exact .inr (by rw [cnt_of_cr hc]; exact h)
  cases m with
  | same hv hd hc _ _ => exact key hc fun ⟨p1, p2⟩ => ⟨by unfold cel; rw [hv]; exact p1, by rw [hd]; exact p2⟩
  | uset i v hi _ hv hd hc _ _ =>
    refine key hc fun ⟨p1, p2⟩ => ⟨?_, by rw [hd]; exact p2⟩
    unfold cel; rw [hv, fset_ne _ _ (by have := ix_odd (.first k); omega)]; exact p1
  | kill e hv hd hc _ _ _ _ _ _ =>
    refine key hc fun ⟨p1, p2⟩ => ⟨?_, ?_⟩
    · unfold cel; rw [hv, before_first]; exact p1
    · rw [hd, fset_apply]; split
      · rfl
      · exact p2
  | fresh e _ hf hv hd hc _ _ _ _ _ _ =>
    rw [cnt_create hc]
    rcases h with ⟨⟨p1, p2⟩, h2⟩ | h
    · by_cases he : e = (A.b k).r
      · rw [ite_eq_left he]; exact .inr (by omega)
      · rw [ite_eq_right he]
        refine .inl ⟨⟨by unfold cel; rw [hv]; exact p1, ?_⟩, by omega⟩
        rw [hd, fset_ne _ _ (Ne.symm he)]; exact p2
    · exact .inr (by omega)
  | prun e _ hv hd hc _ _ => exact key hc fun ⟨p1, p2⟩ => ⟨by unfold cel; rw [hv]; exact p1, by rw [hd]; exact p2⟩
  | role e he hda _ _ hv hd hc _ _ _ _ _ _ _ =>
    refine key hc fun ⟨p1, p2⟩ => ⟨?_, by rw [hd]; exact p2⟩
    unfold cel; rw [hv]
    have hb := before_first A e k a
    cases hr : A.role e with
    | prog => exact absurd hr he
    | elem =>
      simp only [App.graph, hr]
      by_cases ho : k ∈ A.own e
      · exact (rv_setup_scroll A k hs _ _ ho).1
      · rw [rv_setup_ne A _ _ _ ?_, hb]; exact p1
        rintro ⟨j, hj, h' | ⟨_, h' | h'⟩ | ⟨_, h'⟩⟩
        · have := ix_inj.mp h'; cases this
        · have := ix_inj.mp h'; cases this; exact ho hj
        · have := ix_inj.mp h'; cases this
        · exact ix_ne_var _ _ h'
    | scr j =>
      simp only [App.graph, hr, rv_scr]
      by_cases hj : j = k
      · subst hj
        have := (hw.scr e j hr).2.2
        rw [this, p2] at hda; cases hda
      · split
        · rw [fset_ne _ _ (by rw [Ne, ix_inj]; simp [Ne.symm hj]), hb]; exact p1
        · split
          · rw [hb]; exact p1
          · simp only [scrolled]; simp only [fset_apply, ix_inj, reduceCtorEq, ite_false]; rw [hb]; exact p1
    | usr j =>
      simp only [App.graph, hr, rv_usr]
      rw [fset_ne _ _ (ix_ne_var _ _)]
      simp only [fset_apply, ix_inj, reduceCtorEq, ite_false]; rw [hb]; exact p1
    | txt j i =>
      simp only [App.graph, hr, rv_txt]
      simp only [fset_apply, ix_inj, reduceCtorEq, ite_false]; rw [hb]; exact p1

omit hw in
/-- RunTeardown creates no effect (sec-runteardown). -/
theorem runTeardown_cr (d : Bool) (e : Nat) (st : St W) : cr (runTeardown A.graph d e st) = cr st := by
  unfold runTeardown
  split
  · rfl
  · rename_i p _
    have h := (runTd_rec A.graph p { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }).2.2
    unfold cr; rw [h]; simp [List.filter_append]

omit hw in
theorem destroy_cr : ∀ (n e : Nat) (st : St W), A.graph.nEff - e = n → cr (destroy A.graph e st) = cr st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroy_eq]
  have h1 : cr (destroyKids A.graph (fun c => decide (A.graph.kind c ≠ .root)) e st) = cr st := by
    unfold destroyKids
    refine foldl_induct (I := fun a => cr a = cr st) _ _ rfl (fun a c hc ha => ?_)
    split
    · have := (mem_children A.graph).mp hc
      rw [ih (A.graph.nEff - c) (by omega) c a rfl]; exact ha
    · exact ha
  rw [← h1]
  generalize destroyKids A.graph (fun c => decide (A.graph.kind c ≠ .root)) e st = s
  unfold destroyTail
  dsimp only
  have h2 := runTeardown_cr (A := A) true e
    { s with ds := linkEff A.graph e (sigs (s.effDeps e)) [] s.ds, dead := fset s.dead e true }
  generalize runTeardown A.graph true e _ = s' at h2 ⊢
  have h3 : cr s' = cr s := h2
  rw [← h3]; simp [cr, List.filter_append]

omit hw in
theorem destroyKids_cr (P : Nat → Bool) (e : Nat) (st : St W) : cr (destroyKids A.graph P e st) = cr st := by
  unfold destroyKids
  refine foldl_induct (I := fun a => cr a = cr st) _ _ rfl (fun a c _ ha => ?_)
  split
  · rw [destroy_cr _ c a rfl]; exact ha
  · exact ha

omit hw in
theorem runBody_cr (e : Nat) (st : St W) : cr (runBody A.graph e st) = cr st := by
  unfold runBody
  dsimp only
  have h1 := (cr_of_life (runEff_life A.graph e
    (runTeardown A.graph false e (destroyKids A.graph (destroyable A.graph e) e st)))).trans
    ((runTeardown_cr false e _).trans (destroyKids_cr (destroyable A.graph e) e st))
  rw [← h1]; simp [cr, List.filter_append]

omit hw in
theorem boundaryUp_cr : ∀ (a : Nat) (st : St W), cr (boundaryUp A.graph a st) = cr st := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st
  rw [boundaryUp]
  split
  · split
    · rw [destroyKids_cr]; rfl
    · rfl
  · split
    · rfl
    · split
      · rename_i hp; split
        · rfl
        · exact ih _ hp st
      · rfl

omit hw in
theorem handleError_cr (e : Nat) (st : St W) : cr (handleError A.graph e st) = cr st := by
  have hi : ∀ a s, cr (invokeBoundary A.graph a s) = cr s := by
    intro a s; unfold invokeBoundary; split
    · rfl
    · exact boundaryUp_cr a s
  unfold handleError
  split
  · have h := destroy_cr (A := A) _ e { st with exc := false } rfl
    dsimp only
    split
    · exact h
    · rw [hi]; exact h
  · exact hi e st

omit hw in
/-- A run of `e` creates only descendants of `e` (sec-createeffect): not the effect `x`, whose
    parent comes before `e`. -/
theorem runEffect_cnt (x p : Nat) (hx : A.G.parent x = some p) : ∀ (n e : Nat) (st : St W),
    A.graph.nEff - e = n → p < e → cnt x (runEffect A.graph e st) = cnt x st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn hp
  rw [runEffect_eq]
  split
  · rfl
  · have hb := cnt_of_cr (x := x) (runBody_cr (A := A) e st)
    split
    · exact (cnt_of_cr (handleError_cr e _)).trans hb
    · refine foldl_induct (I := fun a => cnt x a = cnt x st) _ _ hb (fun a c hc ha => ?_)
      split
      · unfold createStep
        obtain ⟨m1, m2, m3⟩ := (mem_children A.graph).mp hc
        have hcx : c ≠ x := by
          intro h; subst h
          have : some p = some e := hx.symm.trans m3
          cases this; omega
        have hf : cnt x (fresh c a) = cnt x a := by
          rw [cnt_create (e := c) (a := a) (by simp [cr, fresh, List.filter_append]), ite_eq_right hcx]
          rfl
        split
        · split
          · exact hf.trans ha
          · rw [ih (A.graph.nEff - c) (by omega) c _ rfl (by omega)]; exact hf.trans ha
        · exact ha
      · exact ha


theorem eqOk : EqOk A.graph := hw.eq

/-- The run of an effect with a role (sec-updatereaction). -/
theorem runEff_role (e : Nat) (he : A.role e ≠ .prog) (st : St W) (hx : st.exc = false) :
    let b := runEff A.graph e st
    b.src.val = rv (A.graph.eff e) st.src.val ∧ b.life = st.life ∧ b.exc = false ∧
    (b.effDeps e).map (fun d => (d.sig, d.val)) = tracked A e st.src.val ∧ b.effRan e = true ∧
    (∀ y, y ≠ e → b.effDeps y = st.effDeps y ∧ b.effRan y = st.effRan y) ∧
    b.failed = st.failed.filter (· ≠ e) ∧ b.effStatus e = .clean ∧
    ∀ y, y ≠ e → st.effStatus y = .clean → Off st y (Asg A e) → b.effStatus y = .clean := by
  obtain ⟨hwr, hcase⟩ := role_eff A e he
  have hv : A.graph.variant = .spec := hw.std.1
  obtain ⟨fr, fe, fws⟩ := exec_frm A.graph e (A.graph.eff e) hwr [] [] (runStart e st)
  -- the shape of the run
  have key : ∃ s3 acc ws, execEff A.graph e (A.graph.eff e) [] [] (runStart e st) = (s3, acc, ws) ∧
      s3.exc = false ∧ s3.src.val = rv (A.graph.eff e) st.src.val ∧
      acc.map (fun d => (d.sig, d.val)) = tracked A e st.src.val ∧
      ∀ d ∈ acc, ∃ i, d.sig = .src i ∧ i ∉ ws ∧ s3.src.ver i = d.ver := by
    generalize hr : execEff A.graph e (A.graph.eff e) [] [] (runStart e st) = r at fr fe fws
    obtain ⟨s3, acc, ws⟩ := r
    refine ⟨s3, acc, ws, rfl, ?_⟩
    rcases hcase with ⟨hp, ht⟩ | ⟨i, k, hk, hp, ht, hno⟩
    · obtain ⟨a, b, c⟩ := exec_plain A.graph (eqOk hw) e _ hp [] [] (runStart e st)
      rw [hr] at a b c
      dsimp only at a b c
      subst b
      exact ⟨c.trans hx, a, by rw [ht]; rfl, fun d hd => by cases hd⟩
    · have hr' := hr
      rw [hk] at hr'
      simp only [execEff, getEff, record, lookup, Option.isSome_none, Bool.false_eq_true, ite_false,
        List.nil_append, curVer] at hr'
      obtain ⟨a, b, c⟩ := exec_plain A.graph (eqOk hw) e _ (hp (st.src.val (var i)))
        [⟨.src (var i), st.src.ver (var i), st.src.val (var i)⟩] [] (runStart e st)
      have hr'' : execEff A.graph e (k (st.src.val (var i)))
          [⟨.src (var i), st.src.ver (var i), st.src.val (var i)⟩] [] (runStart e st) = (s3, acc, ws) := hr'
      rw [hr''] at a b c
      dsimp only at a b c
      subst b
      have hnr : ∀ v, ¬ Rw A e (var i) v := by
        intro v h; rcases h with h | h
        · have := var_even i; omega
        · exact hno _ h
      refine ⟨c.trans hx, by rw [a, hk]; rfl, by rw [ht]; rfl, fun d hd => ?_⟩
      rw [List.mem_singleton] at hd; subst hd
      refine ⟨var i, rfl, fun hm => ?_, fr.ver _ hnr⟩
      rcases fws _ hm with h | ⟨v, h⟩
      · cases h
      · exact hnr v h
  obtain ⟨s3, acc, ws, hr, hx3, hval, hacc, hd⟩ := key
  rw [hr] at fr fe
  dsimp only at fr fe
  have hq := runEff_quiet A.graph hv e st s3 acc ws hr hx3 hd
  simp only [hq]
  refine ⟨hval, fr.life, hx3, ?_, by simp [commitEff], fun y hy => ?_, ?_, ?_, fun y hy hc ho => ?_⟩
  · simp only [commitEff, commitVers, hv, fset_same]; exact hacc
  · simp only [commitEff, fset_ne _ _ hy]
    exact ⟨congrFun fr.deps y, congrFun fr.ran y⟩
  · show s3.failed.filter _ = _; rw [fr.fail]; rfl
  · show s3.effStatus e = _; rw [fe]; simp [runStart]
  · show s3.effStatus y = _
    refine fr.clean y (by simp [runStart, fset_ne _ _ hy, hc]) fun d hm => ?_
    obtain ⟨j, h1, h2⟩ := ho d hm
    refine ⟨var j, h1, fun v h => ?_⟩
    rcases h with h | h
    · have := var_even j; omega
    · exact h2 h

/-! ## The operations -/

variable {Q : Nat → W → Prop} (hQ : A.Only Q)
include hQ

omit hQ in
/-- An assignment of a variable by the program. -/
theorem mv_uset {a b : St W} (i : Nat) (v : W) (h : i % 2 = 0 ∧ Q i v) (hv : b.src.val = fset a.src.val i v)
    (f : Frm (fun j w => j = i ∧ w = v) a b) : Mv A Q a b :=
  .uset i v h.1 h.2 hv (St.life_dead f.life) (cr_of_life f.life)
    (Oth.all f.deps f.ran (td_of_life f.life) f.fail (St.life_susp f.life) _)
    fun y hy ho => f.clean y hy fun d hd => by
      obtain ⟨j, h1, h2⟩ := ho d hd; exact ⟨var j, h1, fun _ h => h2 h.1⟩

omit hQ in
theorem exec_go (e : Nat) : ∀ (p : Eff W), Writes (fun i v => i % 2 = 0 ∧ Q i v) p →
    ∀ (acc : List (Dep W)) (ws : List Nat) (st : St W), Go A Q st (execEff A.graph e p acc ws st).1
  | .done, _, _, _, st => Go.refl Q st
  | .throw, _, _, _, st => Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)
  | .read s k, h, acc, ws, st => by
    simp only [execEff]
    exact Go.trans (b := { st with ds := (getEff A.graph st.src [sigs acc ++ [s]] s st.ds).1 })
      (Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)) (exec_go e _ (h _) _ _ _)
  | .readU s k, h, acc, ws, st => by
    simp only [execEff]
    exact Go.trans (b := { st with ds := (getU A.graph st.src [sigs acc] s st.ds).1 })
      (Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)) (exec_go e _ (h _) _ _ _)
  | .write i v next, h, acc, ws, st => by
    simp only [execEff]
    refine Go.trans (fun t => ?_) (exec_go e next h.2 _ _ _)
    have f := setBy_frm A.graph (R := fun j w => j = i ∧ w = v) e st i v ⟨rfl, rfl⟩
    exact ⟨.tail (.refl _) (mv_uset hw i v h.1 (by rw [setBy_src, set_val _ (eqOk hw)]) f),
      fun x p hp => t x p (by rw [← td_of_life f.life]; exact hp)⟩

omit hQ in
theorem runTd_go : ∀ (p : Eff W), Writes (fun i v => i % 2 = 0 ∧ Q i v) p → ∀ (st : St W),
    Go A Q st (runTd A.graph p st)
  | .done, _, st => Go.refl Q st
  | .throw, _, st => Go.refl Q st
  | .read s k, h, st => by simp only [runTd]; exact runTd_go _ (h _) st
  | .readU s k, h, st => by simp only [runTd]; exact runTd_go _ (h _) st
  | .write i v next, h, st => by
    simp only [runTd]
    refine Go.trans (fun t => ?_) (runTd_go next h.2 _)
    have f := set_frm A.graph (R := fun j w => j = i ∧ w = v) st i v ⟨rfl, rfl⟩
    exact ⟨.tail (.refl _) (mv_uset hw i v h.1 (set_val _ (eqOk hw) st i v)
      ⟨f.life, f.deps, f.ran, f.fail, f.ver, f.clean⟩),
      fun x p hp => t x p (by rw [← td_of_life f.life]; exact hp)⟩

omit hQ in
/-- The teardown of an instance (step 5 of sec-instantiatewindowelement). -/
theorem runTd_remove (ks : List Nat) (st : St W) :
    (runTd A.graph (removeAll ks) st).src.val = rv (removeAll ks) st.src.val ∧
      Frm (fun i _ => i % 2 = 1) st (runTd A.graph (removeAll ks) st) := by
  refine ⟨?_, runTd_frm _ _ (removeAll_writes _ (fun c _ => ix_odd c) ks) st⟩
  induction ks generalizing st with
  | nil => rfl
  | cons k ks ih =>
    simp only [removeAll, runTd, rv]
    rw [ih]
    show rv _ (SvelteReactivity.set A.graph st _ _).src.val = _
    rw [set_val _ (eqOk hw)]

omit hQ in
theorem off_odd {a : St W} {y : Nat} (h : Off a y (fun _ => False)) :
    ∀ d ∈ a.effDeps y, ∃ j, d.sig = .src j ∧ ∀ _ : W, ¬ j % 2 = 1 := fun d hd => by
  obtain ⟨j, h1, _⟩ := h d hd; exact ⟨var j, h1, fun _ => by have := var_even j; omega⟩

omit hw hQ in
theorem cr_append (st : St W) (l : List Event) (h : ∀ x ∈ l, ∀ e, x ≠ .create e) (b : St W)
    (hb : b.ev = st.ev ++ l) : cr b = cr st := by
  unfold cr; rw [hb, List.filter_append]
  have : l.filter (fun x => match x with | .create _ => true | _ => false) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    cases x with
    | create e => exact absurd rfl (h _ hx e)
    | _ => simp
  rw [this, List.append_nil]

/-- The end of DestroyEffect of `e` (steps 3 to 6 of sec-destroyeffect). -/
theorem destroyTail_go (e : Nat) (st : St W) : Go A Q st (destroyTail A.graph e st) := by
  intro t
  unfold destroyTail
  dsimp only
  generalize hs2 : ({ st with ds := linkEff A.graph e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true } : St W) = s2
  have hv2 : s2.src = st.src := by rw [← hs2]
  have hd2 : s2.dead = fset st.dead e true := by rw [← hs2]
  have he2 : s2.ev = st.ev := by rw [← hs2]
  have ht2 : s2.td = st.td := by rw [← hs2]
  have h2 : s2.effDeps = st.effDeps ∧ s2.effRan = st.effRan ∧ s2.failed = st.failed ∧ s2.susp = st.susp ∧
    s2.effStatus = st.effStatus := by rw [← hs2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := h2
  -- the state after the teardown, without the last events
  cases hp : st.td e with
  | none =>
    have hr : runTeardown A.graph true e s2 = s2 := by unfold runTeardown; rw [ht2, hp]
    rw [hr]
    refine ⟨.tail (.refl _) (.kill e ?_ hd2 ?_ ?_ (congrFun h2a e) (congrFun h2b e)
      (fun h => by rw [← h2c]; exact h) ?_ ?_), ?_⟩
    · show s2.src.val = _; rw [hv2]; simp [before, hp]
    · exact cr_append _ [.destroy e] (by simp) _ (by show s2.ev ++ _ = _; rw [he2])
    · refine Oth.all ?_ ?_ ?_ ?_ ?_ _
      · exact h2a
      · exact h2b
      · exact ht2
      · exact h2c
      · exact h2d
    · show s2.td e = none; rw [ht2]; exact hp
    · intro y hy _; show s2.effStatus y = _; rw [h2e]; exact hy
    · intro x p hx; exact t x p (by rw [← ht2]; exact hx)
  | some p =>
    have hr : runTeardown A.graph true e s2 =
        runTd A.graph p { s2 with td := fset s2.td e none, ev := s2.ev ++ [.teardown e true] } := by
      unfold runTeardown; rw [ht2, hp]
    rw [hr]
    generalize hs3 : ({ s2 with td := fset s2.td e none, ev := s2.ev ++ [.teardown e true] } : St W) = s3
    have ht3 : s3.td = fset st.td e none := by rw [← hs3, ← ht2]
    have h3 : s3.src = st.src ∧ s3.dead = fset st.dead e true ∧ s3.ev = st.ev ++ [.teardown e true] ∧
        s3.effDeps = st.effDeps ∧ s3.effRan = st.effRan ∧ s3.failed = st.failed ∧ s3.susp = st.susp ∧
        s3.effStatus = st.effStatus := by
      rw [← hs3]; exact ⟨hv2, hd2, by rw [← he2], h2a, h2b, h2c, h2d, h2e⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h3
    clear hs3
    have t3 : Td A Q s3 := by
      intro x q hx; rw [ht3] at hx
      by_cases hxe : x = e
      · subst hxe; simp at hx
      · rw [fset_ne _ _ hxe] at hx; exact t x q hx
    have oth3 : Oth st s3 (· = e) := ⟨fun y _ => by rw [a4], fun y _ => by rw [a5],
      fun y hy => by rw [ht3, fset_ne _ _ hy], fun y _ h => by rw [← a6]; exact h,
      fun y h => by rw [← a7]; exact h⟩
    have hte := t e p hp
    cases hrole : A.role e with
    | prog =>
      rw [hrole] at hte; dsimp only at hte
      obtain ⟨s4, t4⟩ := runTd_go hw p hte s3 t3
      refine ⟨.tail (Steps.trans (.tail (.refl _) (.kill e ?_ a2 ?_ oth3 (congrFun a4 e) (congrFun a5 e)
        (fun h => by rw [← a6]; exact h) ?_ ?_)) s4)
        (.same rfl rfl ?_ ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ h => h⟩ (fun _ h => h)), t4⟩
      · rw [a1]; simp [before, hrole]
      · exact cr_append _ [.teardown e true] (by simp) _ a3
      · rw [ht3]; simp
      · intro y hy _; rw [a8]; exact hy
      · exact cr_append _ [.destroy e] (by simp) _ rfl
    | elem =>
      rw [hrole] at hte; dsimp only at hte; subst hte
      obtain ⟨v4, f4⟩ := runTd_remove hw (A.own e) s3
      refine ⟨.tail (.refl _) (.kill e ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_), ?_⟩
      · show (runTd A.graph (removeAll (A.own e)) s3).src.val = _
        rw [v4, a1]; simp [before, hrole, hp]
      · show (runTd A.graph (removeAll (A.own e)) s3).dead = _; rw [St.life_dead f4.life, a2]
      · refine (cr_append _ [.destroy e] (by simp) _ rfl).trans ((cr_of_life f4.life).trans ?_)
        exact cr_append _ [.teardown e true] (by simp) _ a3
      · refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy h => ?_, fun y h => ?_⟩
        · exact (congrFun f4.deps y).trans (oth3.deps y hy)
        · exact (congrFun f4.ran y).trans (oth3.ran y hy)
        · exact (congrFun (td_of_life f4.life) y).trans (oth3.td y hy)
        · have h' : y ∈ (runTd A.graph (removeAll (A.own e)) s3).failed := h
          rw [f4.fail] at h'; exact oth3.fail y hy h'
        · have h' : (runTd A.graph (removeAll (A.own e)) s3).susp y = true := h
          rw [St.life_susp f4.life] at h'; exact oth3.susp y h'
      · exact (congrFun f4.deps e).trans (congrFun a4 e)
      · exact (congrFun f4.ran e).trans (congrFun a5 e)
      · intro h
        have h' : e ∈ (runTd A.graph (removeAll (A.own e)) s3).failed := h
        rw [f4.fail, a6] at h'; exact h'
      · refine (congrFun (td_of_life f4.life) e).trans ?_; rw [ht3]; simp
      · intro y hy ho
        exact f4.clean y (by rw [a8]; exact hy) (off_odd hw (by unfold Off; rw [a4]; exact ho))
      · intro x q hx
        have h' : (runTd A.graph (removeAll (A.own e)) s3).td x = some q := hx
        rw [td_of_life f4.life] at h'; exact t3 x q h'
    | scr k => rw [hrole] at hte; exact hte.elim
    | usr k => rw [hrole] at hte; exact hte.elim
    | txt j i => rw [hrole] at hte; exact hte.elim

theorem destroy_go : ∀ (n e : Nat) (st : St W), A.graph.nEff - e = n → Go A Q st (destroy A.graph e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroy_eq]
  refine Go.trans ?_ (destroyTail_go hw hQ e _)
  unfold destroyKids
  refine Go.foldl _ _ st (fun a c hc => ?_)
  split
  · have := (mem_children A.graph).mp hc
    exact ih (A.graph.nEff - c) (by omega) c a rfl
  · exact Go.refl Q a

theorem destroyKids_go (P : Nat → Bool) (e : Nat) (st : St W) :
    Go A Q st (destroyKids A.graph P e st) := by
  unfold destroyKids
  refine Go.foldl _ _ st (fun a c _ => ?_)
  split
  · exact destroy_go hw hQ _ c a rfl
  · exact Go.refl Q a

omit hw hQ in
theorem fresh_go (c : Nat) (st : St W) (hc : st.dead c = true)
    (hf : ∀ k, k < A.nB → (A.b k).p.isScroll = true → c = (A.b k).r → st.src.val (ix (.first k)) = flag true) :
    Go A Q st (fresh c st) := by
  intro t
  refine ⟨.tail (.refl _) (.fresh c hc hf rfl rfl ?_ ?_ (by simp [fresh]) (by simp [fresh]) (by simp [fresh])
    (by simp [fresh]) ?_), ?_⟩
  · simp [cr, fresh, List.filter_append]
  · refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y _ h => ?_, fun y h => ?_⟩
    · exact fset_ne _ _ hy
    · exact fset_ne _ _ hy
    · exact fset_ne _ _ hy
    · exact (List.mem_filter.mp h).1
    · by_cases hy : y = c
      · subst hy; simp [fresh] at h
      · have h' : fset st.susp c false y = true := h
        rw [fset_ne _ _ hy] at h'; exact h'
  · intro y hy h; show fset st.effStatus c _ y = _; rw [fset_ne _ _ hy]; exact h
  · intro x p hp
    have h' : fset st.td c none x = some p := hp
    by_cases hx : x = c
    · subst hx; simp at h'
    · rw [fset_ne _ _ hx] at h'; exact t x p h'

omit hQ in
/-- An effect with a role other than an instance has no children. -/
theorem no_children (e : Nat) (h1 : A.role e ≠ .prog) (h2 : A.role e ≠ .elem) : children A.graph e = [] := by
  unfold children
  rw [List.filter_eq_nil_iff]
  intro c _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases hw.leaf c e h.2 with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- Steps 3 to 8 of RunEffect (sec-runeffect) for an effect with a role. -/
theorem runBody_role' (e : Nat) (he : A.role e ≠ .prog) (st : St W) (hd : st.dead e = false)
    (hx : st.exc = false) (hc : st.effStatus e ≠ .clean) (t : Td A Q st) :
    ∃ a, (Steps A Q st (runBody A.graph e st) ∧ Td A Q (runBody A.graph e st)) ∧
      ((runBody A.graph e st).src.val = rv (A.graph.eff e) (before A e a) ∧ (runBody A.graph e st).dead = a.dead) ∧
      ∀ k, k < A.nB → (A.b k).p.isScroll = true → (A.b k).inst = e →
        a.dead (A.b k).r = true ∧ a.dead (A.b k).u = true := by
  obtain ⟨s1, t1⟩ := destroyKids_go hw hQ (destroyable A.graph e) e st t
  have hkids : ∀ k, k < A.nB → (A.b k).p.isScroll = true → (A.b k).inst = e →
      (destroyKids A.graph (destroyable A.graph e) e st).dead (A.b k).r = true ∧
      (destroyKids A.graph (destroyable A.graph e) e st).dead (A.b k).u = true := by
    intro k hk hs hi
    have hel : A.role e = .elem := by rw [← hi]; exact (hw.inst k hk).1
    obtain ⟨r1, r2, r3, r4⟩ := hw.r k hk hs
    obtain ⟨u1, u2, u3, u4⟩ := hw.u k hk hs
    refine ⟨destroyKids_kills _ _ e st _ ((mem_children _).mpr ⟨r4, by rw [← hi]; exact r3, by rw [← hi]; exact r2⟩) ?_,
      destroyKids_kills _ _ e st _ ((mem_children _).mpr ⟨u4, by rw [← hi]; exact u3, by rw [← hi]; exact u2⟩) ?_⟩
    · simp [destroyable, App.graph, hel, r1]
    · simp [destroyable, App.graph, hel, u1]
  have hx1 : (destroyKids A.graph (destroyable A.graph e) e st).exc = false := by
    rw [SvelteReactivity.Pkg05DerivedEffects06.destroyKids_exc]; exact hx
  have hd1 : (destroyKids A.graph (destroyable A.graph e) e st).dead e = false := by
    rw [destroyKids_below _ _ e st e (Nat.le_refl _)]; exact hd
  have hc1 : A.role e ≠ .elem → (destroyKids A.graph (destroyable A.graph e) e st).effStatus e ≠ .clean := by
    intro h; unfold destroyKids; rw [no_children hw e he h]; exact hc
  unfold runBody
  dsimp only
  generalize destroyKids A.graph (destroyable A.graph e) e st = a at s1 t1 hkids hx1 hd1 hc1
  -- the teardown
  have h2 : ∃ s2, runTeardown A.graph false e a = s2 ∧ s2.src.val = before A e a ∧ s2.dead = a.dead ∧
      cr s2 = cr a ∧ s2.effDeps = a.effDeps ∧ s2.effRan = a.effRan ∧ s2.failed = a.failed ∧ s2.susp = a.susp ∧
      (∀ y, y ≠ e → s2.td y = a.td y) ∧ s2.exc = false ∧
      ∀ y, a.effStatus y = .clean → Off a y (fun _ => False) → s2.effStatus y = .clean := by
    refine ⟨_, rfl, ?_⟩
    cases hp : a.td e with
    | none =>
      have hr : runTeardown A.graph false e a = a := by unfold runTeardown; rw [hp]
      rw [hr]
      exact ⟨by simp [before, hp], rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hx1, fun _ h _ => h⟩
    | some p =>
      have hte := t1 e p hp
      cases hrole : A.role e with
      | prog => exact absurd hrole he
      | elem =>
        rw [hrole] at hte; dsimp only at hte; subst hte
        have hr : runTeardown A.graph false e a =
            runTd A.graph (removeAll (A.own e)) { a with td := fset a.td e none, ev := a.ev ++ [.teardown e false] } := by
          unfold runTeardown; rw [hp]
        rw [hr]
        obtain ⟨v4, f4⟩ := runTd_remove hw (A.own e)
          { a with td := fset a.td e none, ev := a.ev ++ [.teardown e false] }
        refine ⟨by rw [v4]; simp [before, hrole, hp], (St.life_dead f4.life).trans rfl, ?_, f4.deps, f4.ran, f4.fail,
          (St.life_susp f4.life).trans rfl, fun y hy => ?_, ?_, fun y hy ho => f4.clean y hy (off_odd hw ho)⟩
        · exact (cr_of_life f4.life).trans (cr_append _ [.teardown e false] (by simp) _ rfl)
        · rw [td_of_life f4.life]; exact fset_ne _ _ hy
        · rw [SvelteReactivity.Pkg05DerivedEffects06.runTd_exc]; exact hx1
      | scr k => rw [hrole] at hte; exact hte.elim
      | usr k => rw [hrole] at hte; exact hte.elim
      | txt j i => rw [hrole] at hte; exact hte.elim
  obtain ⟨s2, hs2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h2
  rw [hs2]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := runEff_role hw e he s2 b9
  rw [c3]
  have htdn : (A.graph.teardown e ((runEff A.graph e s2).effDeps e)) =
      if A.role e = .elem then some (removeAll (A.own e)) else none := by
    cases hrole : A.role e with
    | prog => exact absurd hrole he
    | _ => simp [App.graph, hrole]
  simp only [Bool.false_eq_true, ite_false, htdn]
  refine ⟨a, ⟨.tail s1 (.role e he hd1 hc1 hkids ?_ ?_ ?_ ?_ ?_ c5 (by simp) ?_ c8 ?_), ?_⟩, ⟨?_, ?_⟩, hkids⟩
  · show (runEff A.graph e s2).src.val = _; rw [c1, b1]
  · show (runEff A.graph e s2).dead = _; rw [St.life_dead c2, b2]
  · refine (cr_append (runEff A.graph e s2) [_] ?_ _ rfl).trans ((cr_of_life c2).trans b3)
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp
  · refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y _ h => ?_, fun y h => ?_⟩
    · exact ((c6 y hy).1).trans (congrFun b4 y)
    · exact ((c6 y hy).2).trans (congrFun b5 y)
    · show fset (runEff A.graph e s2).td e _ y = _
      rw [fset_ne _ _ hy, td_of_life c2]; exact b8 y hy
    · have h' : y ∈ (runEff A.graph e s2).failed := h
      rw [c7] at h'; rw [← b6]; exact (List.mem_filter.mp h').1
    · have h' : (runEff A.graph e s2).susp y = true := h
      rw [St.life_susp c2, b7] at h'; exact h'
  · rw [← b1]; exact c4
  · intro h
    have h' : e ∈ (runEff A.graph e s2).failed := h
    rw [c7] at h'; simp at h'
  · intro y hy h ho
    refine c9 y hy (b10 y h fun d hm => ?_) (by unfold Off; rw [b4]; exact ho)
    obtain ⟨j, h1, _⟩ := ho d hm; exact ⟨j, h1, fun h => h⟩
  · intro x p hp
    have h' : fset (runEff A.graph e s2).td e (if A.role e = .elem then some (removeAll (A.own e)) else none) x = some p := hp
    by_cases hxe : x = e
    · subst hxe
      rw [fset_same] at h'
      split at h'
      · rename_i hel; cases h'; rw [hel]
      · cases h'
    · rw [fset_ne _ _ hxe, td_of_life c2, b8 x hxe] at h'; exact t1 x p h'
  · show (runEff A.graph e s2).src.val = _; rw [c1, b1]
  · show (runEff A.graph e s2).dead = _; rw [St.life_dead c2, b2]

theorem runBody_role (e : Nat) (he : A.role e ≠ .prog) (st : St W) (hd : st.dead e = false)
    (hx : st.exc = false) (hc : st.effStatus e ≠ .clean) : Go A Q st (runBody A.graph e st) :=
  fun t => let ⟨_, h, _⟩ := runBody_role' hw hQ e he st hd hx hc t; h

/-- Steps 3 to 8 of RunEffect (sec-runeffect) for an effect of the program. -/
theorem runBody_prog (e : Nat) (he : A.role e = .prog) (st : St W) : Go A Q st (runBody A.graph e st) := by
  intro t
  obtain ⟨s1, t1⟩ := destroyKids_go hw hQ (destroyable A.graph e) e st t
  unfold runBody
  dsimp only
  generalize destroyKids A.graph (destroyable A.graph e) e st = a at s1 t1
  have h2 : ∃ s2, runTeardown A.graph false e a = s2 ∧ Steps A Q a s2 ∧ Td A Q s2 := by
    refine ⟨_, rfl, ?_⟩
    cases hp : a.td e with
    | none =>
      have hr : runTeardown A.graph false e a = a := by unfold runTeardown; rw [hp]
      rw [hr]; exact ⟨.refl _, t1⟩
    | some p =>
      have hte := t1 e p hp
      rw [he] at hte; dsimp only at hte
      have hr : runTeardown A.graph false e a =
          runTd A.graph p { a with td := fset a.td e none, ev := a.ev ++ [.teardown e false] } := by
        unfold runTeardown; rw [hp]
      rw [hr]
      refine (Go.trans (a := a) (b := { a with td := fset a.td e none, ev := a.ev ++ [.teardown e false] })
        (fun t => ⟨.tail (.refl _) (.prun e he rfl rfl (cr_append _ [.teardown e false] (by simp) _ rfl) ?_
        (fun _ _ h => h)), ?_⟩) (runTd_go hw p hte _)) t1
      · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun y hy => fset_ne _ _ hy, fun _ _ h => h, fun _ h => h⟩
      · intro x q hx
        have h' : fset a.td e none x = some q := hx
        by_cases hxe : x = e
        · subst hxe; simp at h'
        · rw [fset_ne _ _ hxe] at h'; exact t x q h'
  obtain ⟨s2, hs2, st2, t2⟩ := h2
  rw [hs2]
  have heff : A.graph.eff e = A.G.eff e := by simp [App.graph, he]
  have hwr : Writes (fun i v => i % 2 = 0 ∧ Q i v) (A.graph.eff e) := by
    rw [heff]; exact Writes.and _ (hw.user.eff e he) (hQ.eff e he)
  obtain ⟨sx, tx⟩ := (Go.trans (Go.same (Q := Q) (A := A) (a := s2) (b := runStart e s2) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun y h => by
      by_cases hy : y = e
      · subst hy; simp [runStart]
      · simp [runStart, fset_ne _ _ hy, h])) (exec_go hw e _ hwr [] [] (runStart e s2))) t2
  have hlife := runEff_life A.graph e s2
  have hsrc := StateExt.runEff_src A.graph e s2
  have hfl := execEff_life A.graph e (A.graph.eff e) [] [] (runStart e s2)
  obtain ⟨hfr, _, _⟩ := exec_frm A.graph e _ hwr [] [] (runStart e s2)
  -- the statuses and the failures after the commit
  have hrest : (∀ y, y ≠ e → (execEff A.graph e (A.graph.eff e) [] [] (runStart e s2)).1.effStatus y = .clean →
        (runEff A.graph e s2).effStatus y = .clean) ∧
      (∀ y, y ≠ e → y ∈ (runEff A.graph e s2).failed → y ∈ s2.failed) := by
    unfold runEff
    generalize execEff A.graph e (A.graph.eff e) [] [] (runStart e s2) = r at hfr
    dsimp only
    split
    · refine ⟨fun y _ h => h, fun y hy h => ?_⟩
      have h' : y ∈ r.1.failed ++ [e] := h
      rcases List.mem_append.mp h' with h' | h'
      · rw [hfr.fail] at h'; exact h'
      · exact absurd (List.mem_singleton.mp h') hy
    · have hsch : ∀ (s : St W) (q : Status) (y : Nat), y ≠ e → (scheduleEffect s e q).effStatus y = s.effStatus y :=
        fun s q y hy => fset_ne _ _ hy
      refine ⟨fun y hy h => ?_, fun y hy h => ?_⟩
      · show (recheck e (selfInvalIf e r.2.1 r.2.2 (commitEff A.graph e r.2.1 r.1))).effStatus y = _
        have h1 : (recheck e (selfInvalIf e r.2.1 r.2.2 (commitEff A.graph e r.2.1 r.1))).effStatus y =
            (selfInvalIf e r.2.1 r.2.2 (commitEff A.graph e r.2.1 r.1)).effStatus y := by
          unfold recheck; split
          · exact hsch _ _ y hy
          · rfl
        have h2 : (selfInvalIf e r.2.1 r.2.2 (commitEff A.graph e r.2.1 r.1)).effStatus y = r.1.effStatus y := by
          unfold selfInvalIf; split
          · unfold selfInval
            refine foldl_induct (I := fun (s : St W) => s.effStatus y = r.1.effStatus y) _ _ rfl (fun s i _ hs => ?_)
            unfold siStep; split
            · rw [hsch _ _ y hy]; exact hs
            · split
              · rw [hsch _ _ y hy]; exact hs
              · exact hs
          · rfl
        rw [h1, h2]; exact h
      · have h' : y ∈ (recheck e (selfInvalIf e r.2.1 r.2.2 (commitEff A.graph e r.2.1 r.1))).failed.filter (· ≠ e) := h
        have h'' := (List.mem_filter.mp h').1
        rw [recheck_failed, selfInvalIf_failed] at h''
        have h3 : y ∈ r.1.failed := h''
        rw [hfr.fail] at h3; exact h3
  have hff := fun x hx => runEff_frame A.graph e s2 x hx
  refine ⟨.tail (s1.trans (st2.trans sx)) (.prun e he ?_ ?_ ?_ ?_ ?_), ?_⟩
  · show (runEff A.graph e s2).src.val = _; rw [hsrc]
  · show (runEff A.graph e s2).dead = _; rw [St.life_dead hlife, St.life_dead hfl]; rfl
  · refine (cr_append (runEff A.graph e s2) [_] ?_ _ rfl).trans ((cr_of_life hlife).trans (cr_of_life hfl).symm)
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp
  · refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy h => ?_, fun y h => ?_⟩
    · exact (hff y hy).1.trans (congrFun hfr.deps y).symm
    · exact (hff y hy).2.trans (congrFun hfr.ran y).symm
    · show fset (runEff A.graph e s2).td e _ y = _
      rw [fset_ne _ _ hy, td_of_life hlife, td_of_life hfl]; rfl
    · rw [hfr.fail]; exact hrest.2 y hy h
    · have h' : (runEff A.graph e s2).susp y = true := h
      rw [St.life_susp hlife] at h'; rw [St.life_susp hfl]; exact h'
  · exact hrest.1
  · intro x p hp
    have h' : fset (runEff A.graph e s2).td e (if (runEff A.graph e s2).exc = true then none
      else A.graph.teardown e ((runEff A.graph e s2).effDeps e)) x = some p := hp
    by_cases hxe : x = e
    · subst hxe
      rw [fset_same] at h'
      split at h'
      · cases h'
      · rw [he]
        have h3 : A.G.teardown x ((runEff A.graph x s2).effDeps x) = some p := by
          simpa [App.graph, he] using h'
        exact Writes.and _ (hw.user.td x _ p he h3) (hQ.td x _ p he h3)
    · rw [fset_ne _ _ hxe, td_of_life hlife] at h'; exact t2 x p h'

theorem runBody_go (e : Nat) (st : St W) (hd : st.dead e = false) (hx : st.exc = false)
    (hc : st.effStatus e ≠ .clean) : Go A Q st (runBody A.graph e st) := by
  by_cases he : A.role e = .prog
  · exact runBody_prog hw hQ e he st
  · exact runBody_role hw hQ e he st hd hx hc

omit hw hQ in
theorem exc_go (st : St W) (b : Bool) : Go A Q st { st with exc := b } :=
  Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)

theorem boundaryUp_go : ∀ (a : Nat) (st : St W), Go A Q st (boundaryUp A.graph a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st
  rw [boundaryUp]
  split
  · split
    · exact (destroyKids_go hw hQ _ a _).pre rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)
    · exact Go.refl Q st
  · split
    · exact Go.refl Q st
    · rename_i p _
      split
      · rename_i hp
        split
        · exact Go.refl Q st
        · exact ih p hp st
      · exact Go.refl Q st

theorem invokeBoundary_go (a : Nat) (st : St W) : Go A Q st (invokeBoundary A.graph a st) := by
  unfold invokeBoundary
  split
  · exact exc_go st false
  · exact boundaryUp_go hw hQ a st

theorem handleError_go (e : Nat) (st : St W) : Go A Q st (handleError A.graph e st) := by
  unfold handleError
  split
  · dsimp only
    have h1 := (exc_go (A := A) (Q := Q) st false).trans (destroy_go hw hQ _ e { st with exc := false } rfl)
    split
    · exact h1.trans (exc_go _ true)
    · exact h1.trans ((exc_go _ true).trans (invokeBoundary_go hw hQ _ _))
  · exact invokeBoundary_go hw hQ e st

/-- After the run of an instance, the effect of step 7 of each of its scroll bindings does not
    exist and `first` is set. -/
theorem runBody_pend (e k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = true) (hi : (A.b k).inst = e)
    (st : St W) (hd : st.dead e = false) (hx : st.exc = false) (hc : st.effStatus e ≠ .clean) (t : Td A Q st) :
    Pend A k (runBody A.graph e st) := by
  have hel : A.role e = .elem := by rw [← hi]; exact (hw.inst k hk).1
  obtain ⟨r1, r2, r3, r4⟩ := hw.r k hk hs
  obtain ⟨a, _, m, hk1⟩ := runBody_role' hw hQ e (by rw [hel]; simp) st hd hx hc t
  obtain ⟨v, d⟩ := m
  refine ⟨?_, by rw [d]; exact (hk1 k hk hs hi).1⟩
  unfold cel; rw [v]
  simp only [App.graph, hel]
  exact (rv_setup_scroll A k hs _ _ ((mem_own A).mpr ⟨hk, hi⟩)).1

/-- The creation of the children of `e` (sec-createeffect), in order. -/
theorem createAll_go (e : Nat) (rn : Nat → St W → St W)
    (hpar : ∀ k, k < A.nB → (A.b k).p.isScroll = true → (A.b k).inst = e → A.G.parent (A.b k).r = some e) :
    ∀ (l : List Nat), l.Nodup → (∀ c ∈ l, c ∈ children A.graph e) →
    (∀ c ∈ l, ∀ s : St W, s.exc = false → s.effStatus c ≠ .clean → Go A Q s (rn c s)) →
    ∀ (st : St W), (∀ k, k < A.nB → (A.b k).p.isScroll = true → (A.b k).inst = e → (A.b k).r ∈ l →
      Td A Q st → Pend A k st) →
    (rn = runEffect A.graph) →
    Go A Q st (l.foldl (fun a c => if a.exc = false ∧ a.dead e = false then createStep A.graph (rn c) c a else a) st)
  | [], _, _, _, st, _, _ => Go.refl Q st
  | c :: l, hn, hm, hrn, st, hp, hrun => by
    rw [List.nodup_cons] at hn
    simp only [List.foldl_cons]
    obtain ⟨m1, m2, m3⟩ := (mem_children A.graph).mp (hm c (List.mem_cons_self ..))
    have hguard : Td A Q st → ∀ k, k < A.nB → (A.b k).p.isScroll = true → c = (A.b k).r →
        st.src.val (ix (.first k)) = flag true := by
      intro t k hk hs hcr
      have hi : (A.b k).inst = e := by
        have h1 := (hw.r k hk hs).2.1
        rw [← hcr] at h1
        have : some (A.b k).inst = some e := h1.symm.trans m3
        cases this; rfl
      exact (hp k hk hs hi (by rw [← hcr]; exact List.mem_cons_self ..) t).1
    have hstep : Go A Q st (if st.exc = false ∧ st.dead e = false then createStep A.graph (rn c) c st else st) := by
      intro t
      split
      · rename_i ha
        unfold createStep
        split
        · rename_i hdc
          have hf := fresh_go (A := A) (Q := Q) c st hdc (hguard t)
          split
          · exact (Go.post (c := { fresh c st with sched := (fresh c st).sched ++ [c] }) hf rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ h => h)) t
          · exact (hf.trans (hrn c (List.mem_cons_self ..) _ ha.1 (by simp [fresh]))) t
        · exact Go.refl Q st t
      · exact Go.refl Q st t
    intro t
    obtain ⟨s1, t1⟩ := hstep t
    refine (Go.trans (fun _ => ⟨s1, t1⟩) (createAll_go e rn hpar l hn.2 (fun c hc => hm c (List.mem_cons_of_mem _ hc))
      (fun c hc => hrn c (List.mem_cons_of_mem _ hc)) _ (fun k hk hs hi hl _ => ?_) hrun)) t
    -- the effect of step 7 of `k` is created later: `first` is still set
    have h0 := hp k hk hs hi (List.mem_cons_of_mem _ hl) t
    have hcr : c ≠ (A.b k).r := fun h => hn.1 (by rw [h]; exact hl)
    have hcnt : cnt (A.b k).r (if st.exc = false ∧ st.dead e = false then createStep A.graph (rn c) c st else st) =
        cnt (A.b k).r st := by
      split
      · unfold createStep
        have hf : cnt (A.b k).r (fresh c st) = cnt (A.b k).r st := by
          rw [cnt_create (e := c) (a := st) (by simp [cr, fresh, List.filter_append]), ite_eq_right hcr]
          rfl
        split
        · split
          · exact hf
          · rw [hrun, runEffect_cnt _ e (hpar k hk hs hi) _ c _ rfl m2]; exact hf
        · rfl
      · rfl
    rcases s1.keep (I := fun s => (Pend A k s ∧ cnt (A.b k).r s = cnt (A.b k).r st) ∨ cnt (A.b k).r st < cnt (A.b k).r s)
      (fun _ _ m => pend_mv hw k hk hs _ m) (.inl ⟨h0, rfl⟩) with h | h
    · exact h.1
    · rw [hcnt] at h; omega

/-- RunEffect (sec-runeffect), with the effects that its run creates. -/
theorem runEffect_go : ∀ (n e : Nat) (st : St W), A.graph.nEff - e = n → st.exc = false →
    st.effStatus e ≠ .clean → Go A Q st (runEffect A.graph e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn hx hc
  rw [runEffect_eq]
  split
  · exact Go.refl Q st
  · rename_i hd
    have hd : st.dead e = false := by simpa using hd
    have hb := runBody_go hw hQ e st hd hx hc
    split
    · exact hb.trans (handleError_go hw hQ e _)
    · intro t
      refine (hb.trans (createAll_go hw hQ e (runEffect A.graph) (fun k hk hs hi => ?_) (children A.graph e) ?_ (fun c hc => hc)
        (fun c hc s hs => ?_) _ (fun k hk hs hi _ _ =>
          runBody_pend hw hQ e k hk hs hi st hd hx hc t) rfl)) t
      · exact (hw.r k hk hs).2.1.trans (congrArg some hi)
      · exact List.nodup_range.filter _
      · have := (mem_children A.graph).mp hc
        exact fun h => ih (A.graph.nEff - c) (by omega) c s rfl hs h

omit hw hQ in
theorem isDirty_go (st : St W) (e : Nat) : Go A Q st (isDirtyEff A.graph st e).2 := by
  unfold isDirtyEff
  split
  · exact Go.refl Q st
  · exact Go.refl Q st
  · dsimp only
    split
    · exact Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)
    · refine Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun y h => ?_)
      show fset st.effStatus e .clean y = _
      by_cases hy : y = e
      · subst hy; simp
      · rw [fset_ne _ _ hy]; exact h

omit hw hQ in
theorem isDirty_status (st : St W) (e : Nat) (h : (isDirtyEff A.graph st e).1 = true) :
    (isDirtyEff A.graph st e).2.effStatus e ≠ .clean := by
  cases hs : st.effStatus e with
  | clean => simp [isDirtyEff, hs] at h
  | dirty => simp [isDirtyEff, hs]
  | maybeDirty =>
    simp only [isDirtyEff, hs] at h ⊢
    split at h
    · rename_i h1; rw [ite_eq_left h1]; simp [hs]
    · cases h

theorem visit_go (st : St W) (e : Nat) : Go A Q st (visit A.graph st e) := by
  unfold visit
  split
  · exact Go.refl Q st
  · rename_i hx
    split
    · dsimp only
      split
      · rename_i hd
        exact (isDirty_go st e).trans (runEffect_go hw hQ _ e _ rfl
          (by rw [isDirtyEff_exc]; simpa using hx) (isDirty_status st e hd))
      · exact isDirty_go st e
    · exact Go.refl Q st

theorem pass_go (st : St W) : Go A Q st (pass A.graph st) := by
  unfold pass
  exact (Go.foldl _ _ _ (fun a e _ => visit_go hw hQ a e)).pre rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)

theorem step_go (st : St W) : Go A Q st (SvelteReactivity.step A.graph st) := by
  unfold SvelteReactivity.step
  dsimp only
  split
  · exact pass_go hw hQ st
  · split
    · exact (pass_go hw hQ st).trans (Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h))
    · unfold commit
      dsimp only
      refine (pass_go hw hQ st).trans (Go.post (Go.pre (Go.foldl (visit A.graph)
        (userRun A.graph (pass A.graph st)) { pass A.graph st with prev := fun _ => none }
        (fun a e _ => visit_go hw hQ a e)) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h))

/-- **A flush is a sequence of moves**, whatever its outcome (sec-flush). -/
theorem flushed_go (n : Nat) (st : St W) : Go A Q st (flushed A n st) := by
  have hstep : ∀ s, Go A Q st s → Go A Q st (SvelteReactivity.step A.graph s) := fun s h => h.trans (step_go hw hQ s)
  have hsame : ∀ s s' : St W, Go A Q st s → s'.src = s.src → s'.dead = s.dead → s'.ev = s.ev → s'.effDeps = s.effDeps →
      s'.effRan = s.effRan → s'.td = s.td → s'.failed = s.failed → s'.susp = s.susp → s'.effStatus = s.effStatus →
      Go A Q st s' := fun s s' h a b c d e f i j k =>
    h.trans (Go.same a b c d e f i j (fun y hy => by rw [k]; exact hy))
  have h0 : Go A Q st { st with flushing := true, tview := st.prev, mid := false, exc := false } :=
    hsame st _ (Go.refl Q st) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  unfold flushed
  cases hf : flush A.graph n st with
  | ok st' =>
    exact (flush_ok_props A.graph (Go A Q st) hstep
      (fun s _ _ _ hs => hsame s _ hs rfl rfl rfl rfl rfl rfl rfl rfl rfl) n st st' h0 hf).1
  | depthExceeded st' =>
    exact flush_depth_props A.graph (Go A Q st) hstep (Go A Q st)
      (fun s hs => hsame s _ hs rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (fun s _ _ _ hs => hsame s _ hs rfl rfl rfl rfl rfl rfl rfl rfl rfl) n st st' h0 hf
  | error st' =>
    exact flush_error_props A.graph (Go A Q st) hstep (Go A Q st)
      (fun s hs => hsame s _ hs rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (fun s _ _ _ hs => hsame s _ hs rfl rfl rfl rfl rfl rfl rfl rfl rfl) n st st' h0 hf

theorem destroyTop_go (e : Nat) (st : St W) : Go A Q st (destroyTop A.graph e st) := by
  unfold destroyTop
  split
  · exact Go.refl Q st
  · exact destroy_go hw hQ _ e st rfl

omit hQ in
theorem createTop_go (e : Nat) (st : St W) : Go A Q st (createTop A.graph e st) := by
  unfold createTop
  split
  · rename_i h
    refine (fresh_go e st h.1 (fun k hk hs he => ?_)).post rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)
    have h1 := (hw.r k hk hs).2.1
    rw [← he] at h1
    have : some (A.b k).inst = none := h1.symm.trans h.2.1
    cases this
  · exact Go.refl Q st

omit hw hQ in
theorem pause_go (e : Nat) (st : St W) : Go A Q st (pause A.graph e st) := by
  unfold pause
  split
  · exact Go.refl Q st
  · obtain ⟨I, h1, _⟩ := pauseRec_shape A.graph _ e { st with paused := fset st.paused e true } rfl
    rw [h1]; exact Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)

omit hw hQ in
theorem resumeRec_go (top : Nat) : ∀ (n e : Nat) (st : St W), A.graph.nEff - e = n →
    Go A Q st (resumeRec A.graph top e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [resumeRec_eq]
  split
  · exact Go.refl Q st
  · refine Go.trans ?_ (Go.foldl _ _ _ (fun a c hc => ?_))
    · split
      · split
        · rename_i h
          refine Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun y hy => ?_)
          show fset st.effStatus e _ y = _
          by_cases hye : y = e
          · subst hye; exact absurd hy h.1
          · rw [fset_ne _ _ hye]; exact hy
        · exact Go.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)
      · exact Go.refl Q st
    · have := (mem_children A.graph).mp hc
      exact ih (A.graph.nEff - c) (by omega) c a rfl

omit hw hQ in
theorem resume_go (e : Nat) (st : St W) : Go A Q st (resume A.graph e st) :=
  (resumeRec_go e _ e _ rfl).pre rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)

end

end SvelteRender.Pkg16SpecialElements05
