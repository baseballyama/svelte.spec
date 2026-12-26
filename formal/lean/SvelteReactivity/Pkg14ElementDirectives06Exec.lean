/-
  Annex D.1, package 14-element-directives-06: what running code, destroying effects and checking
  dependencies do to the memory of a page.

  Clause references: sec-get, sec-set, sec-untrack, sec-adddependency, sec-isdirty,
  sec-destroyeffect, sec-runteardown, sec-newversion.
-/
import SvelteReactivity.Pkg14ElementDirectives06

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR setS_vs)

variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : XGraph V X R) (h : Host V X)

/-- The events that user code itself makes. -/
def Ev.isPrint {V X : Type} : Ev V X → Prop
  | .print _ => True
  | _ => False

/-- A step of the page: the signals keep their invariant and versions identify values
  (sec-newversion), the numbers of effects and of runs do not decrease, and the events are extended
  by events that satisfy `E`. -/
structure Step (E : Ev V X → Prop) (a b : Mem V X R) : Prop where
  vs : VerStep a.ds b.ds
  inv : Inv g b.ds
  next : a.next ≤ b.next
  runs : a.runs ≤ b.runs
  log : ∃ t, b.log = a.log ++ t ∧ ∀ e ∈ t, E e

variable {g}

theorem Step.refl {E : Ev V X → Prop} {a : Mem V X R} (hi : Inv g a.ds) : Step g E a a :=
  ⟨VerStep.refl (curVer_le hi), hi, Nat.le_refl _, Nat.le_refl _, [], by simp, by simp⟩

theorem Step.trans {E : Ev V X → Prop} {a b c : Mem V X R} (h1 : Step g E a b) (h2 : Step g E b c) :
    Step g E a c := by
  obtain ⟨t1, e1, p1⟩ := h1.log
  obtain ⟨t2, e2, p2⟩ := h2.log
  refine ⟨h1.vs.trans h2.vs, h2.inv, Nat.le_trans h1.next h2.next, Nat.le_trans h1.runs h2.runs,
    t1 ++ t2, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact p1 e he
  · exact p2 e he

theorem Step.mono {E F : Ev V X → Prop} (hEF : ∀ e, E e → F e) {a b : Mem V X R} (h1 : Step g E a b) :
    Step g F a b := by
  obtain ⟨t, e, p⟩ := h1.log
  exact ⟨h1.vs, h1.inv, h1.next, h1.runs, t, e, fun x hx => hEF x (p x hx)⟩

theorem Step.push {E : Ev V X → Prop} {a : Mem V X R} (hi : Inv g a.ds) {e : Ev V X} (he : E e) :
    Step g E a (a.push e) :=
  ⟨VerStep.refl (curVer_le hi), hi, Nat.le_refl _, Nat.le_refl _, [e], rfl, by simpa using he⟩

/-- A step that changes neither signals nor events. -/
theorem Step.same {E : Ev V X → Prop} {a b : Mem V X R} (hi : Inv g a.ds) (hd : b.ds = a.ds)
    (hn : a.next ≤ b.next) (hr : a.runs ≤ b.runs) (hl : b.log = a.log) : Step g E a b :=
  ⟨by rw [hd]; exact VerStep.refl (curVer_le hi), by rw [hd]; exact hi, hn, hr, [], by simp [hl], by simp⟩

theorem get_mono (hg : g.Acyclic) (s : Sig) {d : DS V X R} (hi : Inv g d) :
    Frame d (XM.get g s d).1 ∧ VerStep d (XM.get g s d).1 ∧ Inv g (XM.get g s d).1 ∧
      fresh (XM.get g s d).1 s ∧ (XM.get g s d).2 = (XM.get g s d).1.cur s := by
  cases s with
  | src i => exact ⟨Frame.refl d, VerStep.refl (curVer_le hi), hi, by rw [fresh]; trivial, rfl⟩
  | der j =>
    obtain ⟨hu, hv⟩ := get_ok g hg j d hi
    exact ⟨hu.mono.frame, hu.mono.vs, hu.mono.inv, hu.fresh, hv⟩

/-- The graph as the graph of `MachineEffects.lean`, to use its lemma about Set. -/
def mgOf (g : XGraph V X R) : MG V X R := { x := g, kind := fun _ => .user, prog := fun _ => .throw, limit := 0 }

theorem set_vs {d : DS V X R} (hi : Inv g d) (i : Nat) (v : V) : VerStep d (setS g i v d) :=
  setS_vs (mgOf g) hi i v

theorem Step.getS (hg : g.Acyclic) {E : Ev V X → Prop} {m : Mem V X R} (hi : Inv g m.ds) (s : Sig) :
    Step g E m { m with ds := (XM.get g s m.ds).1 } := by
  obtain ⟨_, h2, h3, _, _⟩ := get_mono hg s hi
  exact ⟨h2, h3, Nat.le_refl _, Nat.le_refl _, [], by simp, by simp⟩

theorem Step.setS {E : Ev V X → Prop} {m : Mem V X R} (hi : Inv g m.ds) (i : Nat) (v : V) :
    Step g E m { m with ds := XM.setS g i v m.ds } :=
  ⟨set_vs hi i v, setS_inv g hi i v, Nat.le_refl _, Nat.le_refl _, [], by simp, by simp⟩

/-- The records of a list stay valid when one read is recorded (sec-adddependency). -/
theorem VR.record {d : DS V X R} {acc : List (Dep (Except X V))} (hi : Inv g d) (ha : VR d acc) (s : Sig) :
    VR d (recordX acc s (d.curVer s) (d.cur s)) := by
  intro p hp
  rcases mem_recordX hp with hp | hp
  · exact ha p hp
  · subst hp; exact ⟨curVer_le hi s, fun _ => rfl⟩

/-- The effects that `$effect` creates: they have not run and belong to user code. -/
def Eff.New (e : Eff V X) : Prop := ∃ n b, e = .mk n .user b false [] none []

/-- What running code does (sec-updatereaction). The dependencies recorded are valid; an untracked run
  records none; the effects created are new, with numbers between the old and the new next number;
  the only events are those of the code; the number of runs and the exception do not change. -/
structure ExecOK (tr : Bool) (acc : List (Dep (Except X V))) (ks : List (Eff V X)) (m : Mem V X R)
    (o : Out V X R) : Prop where
  step : Step g Ev.isPrint m o.m
  vr : VR m.ds acc → VR o.m.ds o.acc
  untr : tr = false → o.acc = acc
  sub : ∃ t, o.acc = acc ++ t
  kids : ∃ t, o.kids = ks ++ t ∧ ∀ e ∈ t, e.New ∧ m.next ≤ e.id ∧ e.id < o.m.next
  runs : o.m.runs = m.runs
  exc : o.m.exc = m.exc

theorem exec_ok (hg : g.Acyclic) (tr act : Bool) : ∀ (c : Code V X) (acc : List (Dep (Except X V)))
    (ks : List (Eff V X)) (m : Mem V X R), Inv g m.ds → ExecOK (g := g) tr acc ks m (exec g h tr act c acc ks m) := by
  have base : ∀ (r : Outc V X) acc ks (m : Mem V X R), Inv g m.ds → ExecOK (g := g) tr acc ks m ⟨r, acc, ks, m⟩ :=
    fun r acc ks m hi => ⟨Step.refl hi, id, fun _ => rfl, ⟨[], by simp⟩, ⟨[], by simp⟩, rfl, rfl⟩
  intro c
  induction c with
  | ret v => exact base _
  | payload hu u hd d _ _ => exact base _
  | fn c _ => exact base _
  | throw x => exact base _
  | get s k ih =>
    intro acc ks m hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := get_mono hg s hi
    have q := ih (XM.get g s m.ds).2 (if tr then recordX acc s ((XM.get g s m.ds).1.curVer s) (XM.get g s m.ds).2 else acc) ks
      { m with ds := (XM.get g s m.ds).1 } h3
    rw [exec]
    refine ⟨(Step.getS hg hi s).trans q.step, fun ha => q.vr ?_, fun ht => ?_, ?_, q.kids, q.runs, q.exc⟩
    · split
      · rw [h5]; exact VR.record h3 (ha.step h2) s
      · exact ha.step h2
    · have := q.untr ht; rw [this]; simp [ht]
    · obtain ⟨t, ht⟩ := q.sub
      rw [ht]
      split
      · obtain ⟨t', ht'⟩ := recordX_prefix acc s ((XM.get g s m.ds).1.curVer s) (XM.get g s m.ds).2
        exact ⟨t' ++ t, by rw [ht', List.append_assoc]⟩
      · exact ⟨t, rfl⟩
  | peek s k ih =>
    intro acc ks m hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := get_mono hg s hi
    have q := ih (XM.get g s m.ds).2 acc ks { m with ds := (XM.get g s m.ds).1 } h3
    rw [exec]
    exact ⟨(Step.getS hg hi s).trans q.step, fun ha => q.vr (ha.step h2), q.untr, q.sub, q.kids, q.runs, q.exc⟩
  | set i v k ih =>
    intro acc ks m hi
    have q := ih acc ks { m with ds := XM.setS g i v m.ds } (setS_inv g hi i v)
    rw [exec]
    exact ⟨(Step.setS hi i v).trans q.step, fun ha => q.vr (ha.step (set_vs hi i v)), q.untr, q.sub, q.kids, q.runs, q.exc⟩
  | effect b k _ ih =>
    intro acc ks m hi
    rw [exec]
    split
    · have q := ih acc (ks ++ [.mk m.next .user b false [] none []]) { m with next := m.next + 1 } hi
      refine ⟨(Step.same (a := m) (b := { m with next := m.next + 1 }) hi rfl (Nat.le_succ _) (Nat.le_refl _) rfl).trans q.step, q.vr, q.untr, q.sub, ?_, q.runs, q.exc⟩
      obtain ⟨t, ht, hn⟩ := q.kids
      refine ⟨.mk m.next .user b false [] none [] :: t, by rw [ht, List.append_assoc]; rfl, fun e he => ?_⟩
      rcases List.mem_cons.mp he with he | he
      · subst he; exact ⟨⟨_, _, rfl⟩, Nat.le_refl _, q.step.next⟩
      · obtain ⟨a1, a2, a3⟩ := hn e he
        exact ⟨a1, Nat.le_trans (Nat.le_succ _) a2, a3⟩
    · exact base _ _ _ _ hi
  | tracking k ih => intro acc ks m hi; rw [exec]; exact ih tr acc ks m hi
  | print t k ih =>
    intro acc ks m hi
    have q := ih acc ks (m.push (.print t)) hi
    rw [exec]
    exact ⟨(Step.push hi (e := .print t) trivial).trans q.step, q.vr, q.untr, q.sub, q.kids, q.runs, q.exc⟩

/-- **Code run inside `untrack` records nothing** (step 1.a of sec-applyaction): whatever signals it
  reads, the list of dependencies is unchanged. -/
theorem exec_untracked (hg : g.Acyclic) (act : Bool) (c : Code V X) (acc : List (Dep (Except X V)))
    (ks : List (Eff V X)) (m : Mem V X R) (hi : Inv g m.ds) : (exec g h false act c acc ks m).acc = acc :=
  (exec_ok h hg false act c acc ks m hi).untr rfl

/-! ### The signals that code reads -/

/-- The signals that a run of code reads with Get, in order (step 4 of sec-get). -/
def reads (act : Bool) (tr : Bool) : Code V X → Mem V X R → List Sig
  | .get s k, m => let r := XM.get g s m.ds; s :: reads act tr (k r.2) { m with ds := r.1 }
  | .peek s k, m => let r := XM.get g s m.ds; reads act tr (k r.2) { m with ds := r.1 }
  | .set i v k, m => reads act tr k { m with ds := XM.setS g i v m.ds }
  | .effect _ k, m => if act then reads act tr k { m with next := m.next + 1 } else []
  | .tracking k, m => reads act tr (k tr) m
  | .print t k, m => reads act tr k (m.push (.print t))
  | _, _ => []

theorem recordX_sig (acc : List (Dep (Except X V))) (s : Sig) (ver : Nat) (x : Except X V) :
    ∃ d ∈ recordX acc s ver x, d.sig = s := by
  have := lookup_isSome_recordX acc s ver x
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
  obtain ⟨d, hd, hs, _⟩ := lookup_mem hv
  exact ⟨d, hd, hs⟩

/-- **Every signal that tracked code reads is a dependency** (sec-adddependency). -/
theorem exec_reads (hg : g.Acyclic) (act : Bool) : ∀ (c : Code V X) (acc : List (Dep (Except X V)))
    (ks : List (Eff V X)) (m : Mem V X R), Inv g m.ds → ∀ s ∈ reads (g := g) act true c m,
    ∃ d ∈ (exec g h true act c acc ks m).acc, d.sig = s := by
  intro c
  induction c with
  | ret | payload | fn | throw => intro acc ks m hi s hs; simp [reads] at hs
  | get t k ih =>
    intro acc ks m hi s hs
    have h3 := (get_mono hg t hi).2.2.1
    rw [exec]
    simp only [reads, List.mem_cons] at hs
    rcases hs with hs | hs
    · obtain ⟨q, hq⟩ := (exec_ok h hg true act (k (XM.get g t m.ds).2) (if true then recordX acc t ((XM.get g t m.ds).1.curVer t) (XM.get g t m.ds).2 else acc) ks { m with ds := (XM.get g t m.ds).1 } h3).sub
      obtain ⟨d, hd, hds⟩ := recordX_sig acc t ((XM.get g t m.ds).1.curVer t) (XM.get g t m.ds).2
      exact ⟨d, by rw [hq]; exact List.mem_append_left _ hd, hds.trans hs.symm⟩
    · exact ih _ _ _ _ h3 s hs
  | peek t k ih =>
    intro acc ks m hi s hs
    rw [exec]; exact ih _ _ _ _ (get_mono hg t hi).2.2.1 s hs
  | set i v k ih => intro acc ks m hi s hs; rw [exec]; exact ih _ _ _ (setS_inv g hi i v) s hs
  | effect b k _ ih =>
    intro acc ks m hi s hs
    rw [exec]
    cases act with
    | false => simp [reads] at hs
    | true => simp only [reads, ↓reduceIte] at hs ⊢; exact ih _ _ _ (by exact hi) s hs
  | tracking k ih => intro acc ks m hi s hs; rw [exec]; exact ih _ _ _ _ hi s hs
  | print t k ih => intro acc ks m hi s hs; rw [exec]; exact ih _ _ (m.push (.print t)) hi s hs

/-! ### IsDirty -/

/-- What IsDirty does: it only brings deriveds up to date; if it finds nothing changed, every
  recorded signal is up to date and has the recorded version. -/
theorem stale_ok (hg : g.Acyclic) : ∀ (l : List (Dep (Except X V))) (d : DS V X R), Inv g d →
    Frame d (stale g l d).2 ∧ VerStep d (stale g l d).2 ∧ Inv g (stale g l d).2 ∧
    ((stale g l d).1 = false → ∀ p ∈ l, fresh (stale g l d).2 p.sig ∧ (stale g l d).2.curVer p.sig = p.ver)
  | [], d, hi => ⟨Frame.refl d, VerStep.refl (curVer_le hi), hi, fun _ p hp => by simp at hp⟩
  | p :: ps, d, hi => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := get_mono hg p.sig hi
    simp only [stale]
    split
    · rename_i hv
      obtain ⟨a1, a2, a3, a4⟩ := stale_ok hg ps (XM.get g p.sig d).1 h3
      refine ⟨h1.trans a1, h2.trans a2, a3, fun hf q hq => ?_⟩
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq
        exact ⟨fresh_frame a1 _ h4, by rw [(frame_cur a1 h4).2]; exact hv⟩
      · exact a4 hf q hq
    · exact ⟨h1, h2, h3, fun hf => by simp at hf⟩

/-- A signal whose version is not the recorded one does not get that version again. -/
theorem moved_step {a b : DS V X R} (hv : VerStep a b) {s : Sig} {n : Nat} (hle : n ≤ a.wv)
    (hne : a.curVer s ≠ n) : b.curVer s ≠ n := by
  by_cases hs : b.curVer s = a.curVer s
  · rw [hs]; exact hne
  · have := hv.verFresh s hs; omega

/-- A changed dependency makes the effect dirty. -/
theorem stale_moved (hg : g.Acyclic) {l : List (Dep (Except X V))} {d : DS V X R} (hi : Inv g d) (hr : VR d l)
    {p : Dep (Except X V)} (hp : p ∈ l) (hne : d.curVer p.sig ≠ p.ver) : (stale g l d).1 = true := by
  obtain ⟨_, h2, _, h4⟩ := stale_ok hg l d hi
  cases hs : (stale g l d).1 with
  | true => rfl
  | false => exact absurd (h4 hs p hp).2 (moved_step h2 (hr p hp).1 hne)

/-- If every recorded signal has the recorded version in a later state, IsDirty finds nothing. -/
theorem stale_later (hg : g.Acyclic) : ∀ (l : List (Dep (Except X V))) (d e : DS V X R), Inv g d → VR d l →
    VerStep (stale g l d).2 e → (∀ p ∈ l, e.curVer p.sig = p.ver) → (stale g l d).1 = false
  | [], _, _, _, _, _, _ => rfl
  | p :: ps, d, e, hi, hr, hv, he => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := get_mono hg p.sig hi
    simp only [stale] at hv ⊢
    by_cases hc : (XM.get g p.sig d).1.curVer p.sig = p.ver
    · simp only [hc, ↓reduceIte] at hv ⊢
      exact stale_later hg ps _ e h3 (fun q hq => (hr.step h2) q (List.mem_cons_of_mem _ hq)) hv
        (fun q hq => he q (List.mem_cons_of_mem _ hq))
    · simp only [hc, ↓reduceIte] at hv
      exact absurd (he p (List.mem_cons_self ..)) (moved_step hv (Nat.le_trans (hr p (List.mem_cons_self ..)).1 h2.wv) hc)

/-- A source whose value is not the value read has changed its version. -/
theorem moved_src {l : List (Dep (Except X V))} {d : DS V X R} (hr : VR d l) {p : Dep (Except X V)} (hp : p ∈ l)
    (hne : d.cur p.sig ≠ p.val) : d.curVer p.sig ≠ p.ver :=
  fun hv => hne ((hr p hp).2 hv)

end SvelteReactivity.Pkg14ElementDirectives06
