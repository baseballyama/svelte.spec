/-
  Annex D.1, package 07-reactivity-05: the primitive changes of the machine as a relation (`Mic`), with the condition
  under which `go` performs each of them, and the invariant of the reachable states (`Inv`), which they keep.

  Clause references: those of `Pkg07Reactivity05Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity05Signals

namespace SvelteReactivity.Pkg07Reactivity05

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V}

/-- The parts of an effect record that decide whether the effect runs, is suspended or has a signal. -/
structure EKeep (a b : ER V) : Prop where
  kind : b.kind = a.kind
  deps : b.deps = a.deps
  td : b.td = a.td
  ctl : b.ctl = a.ctl
  dead : b.dead = a.dead
  pending : b.pending = a.pending
  susp : b.susp = a.susp
  inert : b.inert = a.inert
  dying : a.dying = true → b.dying = true

theorem EKeep.refl (a : ER V) : EKeep a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

/-- A change that the requirements of this package say nothing about: links between records, flags, reads, listeners. -/
structure Ben (a b : St V) : Prop where
  log : b.log = a.log
  ks : b.runs.map Run.key = a.runs.map Run.key
  nr : b.nr = a.nr
  nc : b.nc = a.nc
  cut : b.cut = a.cut
  wv : b.wv = a.wv
  sver : b.sver = a.sver
  coll : b.coll = a.coll
  seen : b.seen = a.seen
  ne : b.ne = a.ne
  nd : a.nd ≤ b.nd
  ab : ∀ s, (b.sigs s).aborted = (a.sigs s).aborted
  ctl : ∀ d, (b.ders d).ctl = (a.ders d).ctl
  stale : ∀ d, (b.ders d).stale = (a.ders d).stale
  redo : ∀ d, (b.ders d).redo = (a.ders d).redo
  clean : ∀ d, (b.ders d).clean = true → (a.ders d).clean = true
  eff : ∀ e, EKeep (a.effs e) (b.effs e)
  owned : ∀ d e, d < a.nd → e ∈ (a.ders d).owned → e ∈ (b.ders d).owned ∨ (b.effs e).dead = true

/-- The events that no requirement of this package restricts, and which no other primitive change records. -/
def plain : Ev V → Bool
  | .get _ | .check _ | .rerun .. | .td _ | .susp _ | .destroying _ | .dead _ | .connect _ | .caught .. | .say _ | .out _ => true
  | _ => false

theorem plain_dull {ev : Ev V} (h : plain ev = true) : dull ev = true := by cases ev <;> first | rfl | cases h

/-- The innermost run is run `F` and satisfies `P`. -/
def Top1 (st : St V) (P : Run → Prop) : Prop := ∃ F rest, st.runs = F :: rest ∧ P F

/-- The reasons that are a disconnection of derived `d`. -/
def AWhy.disconnects (w : AWhy) (d : Nat) : Prop := w = .disc d ∨ w = .cut d

/-- One primitive change, with its condition. `fl`: it may belong to the traversals of a flush, not to code. -/
inductive Mic (cf : Cfg V) (fl : Bool) (st : St V) : St V → Prop where
  | ben {st' : St V} (h : Ben st st') : Mic cf fl st st'
  | flow {st' : St V} (hf : fl = true) (h : Ben { st with coll := st'.coll, seen := st'.seen } st') : Mic cf fl st st'
  | emit (ev : Ev V) (h : plain ev = true) : Mic cf fl st (st.emit ev)
  | setSrc (td : Bool) (i : Nat) (v : V) : Mic cf fl st (setSrc td i v st)
  | newEff (kind : EKind) (fn : Prog V) (h : Err V → Prog V) (ae : Option Nat) : Mic cf fl st (newEff kind fn h ae st)
  | pushD (d : Nat) (h : st.evaluating d = false) (hd : d < st.nd) : Mic cf fl st (pushD d st)
  | callD (d : Nat) (h : Top1 st (fun F => F.rx = .der d ∧ F.called = false)) (hc : (st.ders d).ctl = none) :
      Mic cf fl st (callD d st)
  | pushE (e : Nat) (w : Why) (h : (st.effs e).pending = true ∨ (st.effs e).susp = true ∨ st.runs = [])
      (hd : (st.effs e).dead = false) (ht : (st.effs e).td = none) (hc : (st.effs e).ctl = none) : Mic cf fl st (pushE e w st)
  | getSig (F : Run) (rest : List Run) (h : st.runs = F :: rest) (hc : F.called = true) (hd : F.done = false) :
      Mic cf fl st (getSig F rest st).2
  | finish (h : Top1 st (fun F => F.called = true)) : Mic cf fl st (finish st)
  | popRun (h : Top1 st (fun F => F.called = false)) : Mic cf fl st (popRun st)
  | popD (d : Nat) (h : Top1 st (fun F => F.rx = .der d ∧ F.called = true ∧ F.done = true ∧ (F.ctl ≠ none → F.id ∉ st.cut))) :
      Mic cf fl st (popD d st)
  | popE (e : Nat) (td : Option (Prog V)) (r : Bool) (h : Top1 st (fun F => F.rx = .eff e ∧ F.called = true ∧ F.done = true)) : Mic cf fl st (popE e td r st)
  | commitE (e : Nat) (F : Run) (h : Top1 st (fun G => G.rx = .eff e)) : Mic cf fl st (commitE e F st)
  | abortCtl (x : Rx) (s : Nat) (w : AWhy) (h : st.ctlOf x = some s) (hw : w.names x) (hd : ∀ d, w.disconnects d → (st.ders d).redo = true) : Mic cf fl st (abortCtl x s w st)
  | abortTop (s : Nat) (w : AWhy) (h : Top1 st (fun F => F.ctl = some s ∧ F.done = true ∧ w.names F.rx)) (hd : ∀ d, w.disconnects d → (st.ders d).redo = true) :
      Mic cf fl st (abortTop s w st)
  | storeD (d : Nat) (r : Except (Err V) V) : Mic cf fl st (storeD cf d r st)
  | inertD (d : Nat) : Mic cf fl st (inertD d st)
  | setClean (d : Nat) : Mic cf fl st (setClean d st)
  | setStale (k : Nat) (h : k < st.nd) : Mic cf fl st (setStale k st)
  | disc (k : Nat) (h : (st.ders k).ctl = none) : Mic cf fl st (disconnect k (cutRun k st))
  | untd (e : Nat) : Mic cf fl st (st.setE e { st.effs e with td := none })
  | susp (e : Nat) (h : (st.effs e).td.isSome = true ∨ (st.effs e).ctl.isSome = true) :
      Mic cf fl st (st.setE e { st.effs e with td := none, deps := [], kids := [], pending := false, susp := true })
  | clearDeps (e : Nat) (h : (st.effs e).dying = true) : Mic cf fl st (clearDeps e st)
  | kill (e : Nat) : Mic cf fl st (st.setE e { st.effs e with dead := true, deps := [] })

/-- A sequence of primitive changes. -/
inductive Steps (cf : Cfg V) (fl : Bool) (st : St V) : St V → Prop where
  | refl : Steps cf fl st st
  | snoc {a b : St V} (h : Steps cf fl st a) (m : Mic cf fl a b) : Steps cf fl st b

variable {fl : Bool}

theorem Mic.one {a b : St V} (m : Mic cf fl a b) : Steps cf fl a b := .snoc .refl m

theorem Steps.trans {a b c : St V} (h1 : Steps cf fl a b) (h2 : Steps cf fl b c) : Steps cf fl a c := by
  induction h2 with
  | refl => exact h1
  | snoc _ m ih => exact .snoc ih m

theorem Steps.up {a b : St V} (h : Steps cf false a b) : Steps cf fl a b := by
  induction h with
  | refl => exact .refl
  | snoc _ m ih =>
    refine .snoc ih ?_
    cases m
    case flow hf _ => cases hf
    case ben h => exact .ben h
    case emit h => exact .emit _ h
    case setSrc => exact .setSrc _ _ _
    case newEff => exact .newEff _ _ _ _
    case pushD h h' => exact .pushD _ h h'
    case callD h h' => exact .callD _ h h'
    case pushE h1 h2 h3 h4 => exact .pushE _ _ h1 h2 h3 h4
    case getSig h1 h2 h3 => exact .getSig _ _ h1 h2 h3
    case finish h => exact .finish h
    case popRun h => exact .popRun h
    case popD h => exact .popD _ h
    case popE h => exact .popE _ _ _ h
    case commitE h => exact .commitE _ _ h
    case abortCtl h h' h'' => exact .abortCtl _ _ _ h h' h''
    case abortTop h h' => exact .abortTop _ _ h h'
    case storeD => exact .storeD _ _
    case inertD => exact .inertD _
    case setClean => exact .setClean _
    case setStale h => exact .setStale _ h
    case disc h => exact .disc _ h
    case untd => exact .untd _
    case susp h => exact .susp _ h
    case clearDeps h => exact .clearDeps _ h
    case kill => exact .kill _

/-- A property that every primitive change keeps holds after a sequence of them. -/
theorem Steps.keep {P : St V → Prop} (hP : ∀ a b, Mic cf fl a b → P a → P b) {a b : St V}
    (h : Steps cf fl a b) (ha : P a) : P b := by
  induction h with
  | refl => exact ha
  | snoc _ m ih => exact hP _ _ m ih

/-! ### The invariant -/

/-- The records of effects and the runs in progress. -/
structure InvE (st : St V) : Prop where
  pend : ∀ e, (st.effs e).pending = true → (st.effs e).td = none ∧ (st.effs e).ctl = none ∧ (st.effs e).deps = [] ∧ (st.effs e).susp = false
  susp : ∀ e, (st.effs e).susp = true → (st.effs e).td = none ∧ (st.effs e).deps = []
  run : ∀ k, k ∈ st.runs.map Run.key → ∀ e, k.rx = .eff e → k.called = true ∧ e < st.ne ∧ (st.effs e).td = none ∧ (st.effs e).susp = false ∧ (st.effs e).pending = false
  fresh : ∀ e, st.ne ≤ e → (st.effs e).ctl = none ∧ (st.effs e).dead = true ∧ (st.effs e).td = none ∧ (st.effs e).deps = [] ∧
    (st.effs e).pending = false ∧ (st.effs e).susp = false
  runD : ∀ k, k ∈ st.runs.map Run.key → ∀ d, k.rx = .der d → d < st.nd
  freshD : ∀ d, st.nd ≤ d → (st.ders d).ctl = none ∧ (st.ders d).stale = false ∧ (st.ders d).redo = false

/-- The invariant of the machine. -/
structure Inv (st : St V) : Prop where
  s : Sound (Pkg07Reactivity05.view st)
  e : InvE st

theorem view_ext {a b : St V} (h1 : b.log = a.log) (h2 : b.runs.map Run.key = a.runs.map Run.key) (h3 : b.nr = a.nr)
    (h4 : b.nc = a.nc) (h5 : ∀ x, b.ctlOf x = a.ctlOf x) (h6 : ∀ s, (b.sigs s).aborted = (a.sigs s).aborted)
    (h7 : b.cut = a.cut) : view b = view a := by
  unfold view; rw [h1, h2, h3, h4, h7, funext h5, funext h6]

theorem Ben.view {a b : St V} (h : Ben a b) : Pkg07Reactivity05.view b = Pkg07Reactivity05.view a :=
  view_ext h.log h.ks h.nr h.nc (fun x => by cases x with | eff e => exact (h.eff e).ctl | der d => exact h.ctl d) h.ab h.cut

theorem InvE.ben {a b : St V} (h : InvE a) (g : Ben a b) : InvE b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; have k := g.eff e; rw [k.pending, k.td, k.ctl, k.deps, k.susp]; exact h.pend e
  · intro e; have k := g.eff e; rw [k.td, k.deps, k.susp]; exact h.susp e
  · rw [g.ks]; intro j hj e he; have k := g.eff e; rw [k.td, k.susp, k.pending, g.ne]; exact h.run j hj e he
  · rw [g.ne]; intro e he; have k := g.eff e; rw [k.td, k.susp, k.pending, k.ctl, k.dead, k.deps]; exact h.fresh e he
  · rw [g.ks]; exact fun j hj d hd => Nat.lt_of_lt_of_le (h.runD j hj d hd) g.nd
  · intro d hd; rw [g.ctl, g.stale, g.redo]; exact h.freshD d (Nat.le_trans g.nd hd)

/-- A change of the record of one effect. -/
theorem InvE.setE {st st' : St V} (h : InvE st) (e : Nat) (r : ER V) (he : st'.effs = fset st.effs e r) (hn : st'.ne = st.ne)
    (hd : st'.ders = st.ders) (hnd : st'.nd = st.nd)
    (hk : ∀ k, k ∈ st'.runs.map Run.key → k ∈ st.runs.map Run.key ∨ (k.rx = .eff e ∧ k.called = true ∧ e < st.ne))
    (h1 : r.pending = true → r.td = none ∧ r.ctl = none ∧ r.deps = [] ∧ r.susp = false)
    (h2 : r.susp = true → r.td = none ∧ r.deps = [])
    (h3 : (∃ k, k ∈ st'.runs.map Run.key ∧ k.rx = .eff e) → r.td = none ∧ r.susp = false ∧ r.pending = false)
    (h4 : st.ne ≤ e → r.ctl = none ∧ r.dead = true ∧ r.td = none ∧ r.deps = [] ∧ r.pending = false ∧ r.susp = false) : InvE st' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [he]; by_cases hx : x = e
    · subst hx; simpa using h1
    · rw [fset_ne _ _ hx]; exact h.pend x
  · intro x; rw [he]; by_cases hx : x = e
    · subst hx; simpa using h2
    · rw [fset_ne _ _ hx]; exact h.susp x
  · intro k hk' x hx; rw [he]; by_cases hxe : x = e
    · subst hxe; rw [hn, show fset st.effs x r x = r by simp]
      rcases hk k hk' with a | a
      · exact ⟨(h.run k a x hx).1, (h.run k a x hx).2.1, h3 ⟨k, hk', hx⟩⟩
      · exact ⟨a.2.1, a.2.2, h3 ⟨k, hk', hx⟩⟩
    · rw [fset_ne _ _ hxe, hn]
      rcases hk k hk' with a | a
      · exact h.run k a x hx
      · rw [hx] at a; exact absurd (by simpa using a.1) hxe
  · intro x hx; rw [he]; rw [hn] at hx; by_cases hxe : x = e
    · subst hxe; simpa using h4 hx
    · rw [fset_ne _ _ hxe]; exact h.fresh x hx
  · intro k hk' d hx; rw [hnd]; rcases hk k hk' with a | a
    · exact h.runD k a d hx
    · rw [a.1] at hx; cases hx
  · rw [hd, hnd]; exact h.freshD

/-- A change of the record of one derived. -/
theorem InvE.setD {st st' : St V} (h : InvE st) (he : st'.effs = st.effs) (hn : st'.ne = st.ne)
    (hk : ∀ k, k ∈ st'.runs.map Run.key → k ∈ st.runs.map Run.key ∨ ∃ d, k.rx = .der d ∧ d < st'.nd)
    (hnd : st.nd ≤ st'.nd)
    (hf : ∀ d, st'.nd ≤ d → (st'.ders d).ctl = none ∧ (st'.ders d).stale = false ∧ (st'.ders d).redo = false) : InvE st' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hf⟩ <;> try rw [he]
  · exact h.pend
  · exact h.susp
  · rw [hn]; intro k hk' x hx; rcases hk k hk' with a | ⟨d, a⟩
    · exact h.run k a x hx
    · rw [a.1] at hx; cases hx
  · rw [hn]; exact h.fresh
  · intro k hk' d hx; rcases hk k hk' with a | ⟨d', a, b⟩
    · exact Nat.lt_of_lt_of_le (h.runD k a d hx) hnd
    · rw [a] at hx; cases hx; exact b

theorem emit_view (st : St V) (ev : Ev V) : view (st.emit ev) = { view st with log := st.log ++ [ev] } := rfl

theorem InvE.emit {st : St V} (h : InvE st) (ev : Ev V) : InvE (st.emit ev) := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

theorem ctlOf_setD_same {st : St V} {d : Nat} {r : DR V} (h : r.ctl = (st.ders d).ctl) (x : Rx) : (st.setD d r).ctlOf x = st.ctlOf x := by
  cases x with
  | eff e => rfl
  | der k => by_cases hk : k = d
             · subst hk; simpa [St.ctlOf, St.setD] using h
             · simp [St.ctlOf, St.setD, fset_ne _ _ hk]

theorem ctlOf_setE_same {st : St V} {e : Nat} {r : ER V} (h : r.ctl = (st.effs e).ctl) (x : Rx) : (st.setE e r).ctlOf x = st.ctlOf x := by
  cases x with
  | der e => rfl
  | eff k => by_cases hk : k = e
             · subst hk; simpa [St.ctlOf, St.setE] using h
             · simp [St.ctlOf, St.setE, fset_ne _ _ hk]

theorem view_setE {st : St V} {e : Nat} {r : ER V} (h : r.ctl = (st.effs e).ctl) : view (st.setE e r) = view st :=
  view_ext rfl rfl rfl rfl (ctlOf_setE_same h) (fun _ => rfl) rfl

theorem view_setD {st : St V} {d : Nat} {r : DR V} (h : r.ctl = (st.ders d).ctl) : view (st.setD d r) = view st :=
  view_ext rfl rfl rfl rfl (ctlOf_setD_same h) (fun _ => rfl) rfl

theorem InvE.setD' {st : St V} (h : InvE st) (d : Nat) (r : DR V) (h1 : r.ctl = (st.ders d).ctl)
    (h2 : r.stale = true ∨ r.redo = true → d < st.nd ∨ (st.ders d).stale = true ∨ (st.ders d).redo = true) : InvE (st.setD d r) := by
  refine h.setD rfl rfl (fun k hk => .inl hk) (Nat.le_refl _) (fun k hk => ?_)
  obtain ⟨a, b⟩ := h.freshD k hk
  by_cases hkd : k = d
  · subst hkd; simp only [St.setD, fset_same]
    refine ⟨h1.trans a, ?_⟩
    have hn : ¬ (r.stale = true ∨ r.redo = true) := by
      intro hs; rcases h2 hs with c | c | c
      · exact absurd hk (Nat.not_le_of_lt c)
      · rw [b.1] at c; cases c
      · rw [b.2] at c; cases c
    constructor
    · cases hs : r.stale with
      | false => rfl
      | true => exact absurd (.inl hs) hn
    · cases hs : r.redo with
      | false => rfl
      | true => exact absurd (.inr hs) hn
  · simp only [St.setD, fset_ne _ _ hkd]; exact ⟨a, b⟩

theorem evaluating_iff {st : St V} {d : Nat} : st.evaluating d = true ↔ ∃ k, k ∈ st.runs.map Run.key ∧ k.rx = .der d := by
  unfold St.evaluating; simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
  exact ⟨fun ⟨F, a, b⟩ => ⟨F.key, ⟨F, a, rfl⟩, b⟩, fun ⟨_, ⟨F, a, rfl⟩, b⟩ => ⟨F, a, b⟩⟩

/-- Every primitive change keeps the invariant. -/
theorem mic_inv {a b : St V} (m : Mic cf fl a b) (h : Inv a) : Inv b := by
  obtain ⟨hs, he⟩ := h
  cases m with
  | ben g => exact ⟨by rw [g.view]; exact hs, he.ben g⟩
  | flow _ g =>
    have e1 : Inv { a with coll := b.coll, seen := b.seen } := ⟨hs, ⟨he.1, he.2, he.3, he.4, he.5, he.6⟩⟩
    exact ⟨by rw [g.view]; exact e1.s, e1.e.ben g⟩
  | emit ev hp => exact ⟨hs.dull (plain_dull hp), he.emit ev⟩
  | setSrc td i v =>
    exact ⟨hs.dull (ev := .wrote i v) rfl, he.setD rfl rfl (fun k hk => .inl hk) (Nat.le_refl _) (fun d hd => he.freshD d hd)⟩
  | newEff kind fn hh ae =>
    have hf := he.fresh a.ne (Nat.le_refl _)
    constructor
    · have : view (newEff kind fn hh ae a) = view a := view_ext rfl rfl rfl rfl (fun x => by
        cases x with
        | der d => rfl
        | eff e => by_cases h : e = a.ne
                   · subst h; simp [St.ctlOf, newEff, hf.1]
                   · simp [St.ctlOf, newEff, fset_ne _ _ h]) (fun _ => rfl) rfl
      rw [this]; exact hs
    · refine ⟨?_, ?_, ?_, ?_, ?_, he.freshD⟩
      · intro e; simp only [newEff]; by_cases h : e = a.ne
        · subst h; simp
        · rw [fset_ne _ _ h]; exact he.pend e
      · intro e; simp only [newEff]; by_cases h : e = a.ne
        · subst h; simp
        · rw [fset_ne _ _ h]; exact he.susp e
      · intro k hk e hx; have := he.run k hk e hx; simp only [newEff]
        rw [fset_ne _ _ (by omega)]; exact ⟨this.1, by omega, this.2.2⟩
      · intro e hx; simp only [newEff] at hx ⊢; rw [fset_ne _ _ (by omega)]; exact he.fresh e (by omega)
      · exact he.runD
  | pushD d hev hd =>
    refine ⟨((hs.push (x := .der d) (b := false) ?_ (fun h => by cases h)).dull (ev := .renew d a.nr) rfl), ?_⟩
    · intro k hk hx; rw [evaluating_iff.mpr ⟨k, hk, hx⟩] at hev; cases hev
    · refine he.setD rfl rfl (fun k hk => ?_) (Nat.le_refl _) he.freshD
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inr ⟨d, rfl, hd⟩
      · exact .inl hk
  | callD d ht hc =>
    obtain ⟨F, rest, hr, hx, hu⟩ := ht
    have hv : callD d a = ({ a with runs := { F with called := true } :: rest }.setD d { a.ders d with redo := false }).emit (.eval d F.id) := by unfold callD; rw [hr]
    have hk : (view a).ks = F.key :: rest.map Run.key := by simp [view, hr]
    have hlt := he.runD F.key (by simp [hr]) d hx
    rw [hv]; constructor
    · rw [emit_view, view_setD (by rfl)]
      have h1 := hs.top (k' := { F with called := true }.key) hk rfl rfl rfl rfl rfl (by
        show a.ctlOf F.rx = none; rw [hx]; exact hc)
      refine h1.emit (ev := .eval d F.id) ⟨by simp, by simp, by simp, by simp⟩ ?_
      refine h1.all_aborted (x := .der d) hc (fun k hk' hxk => ?_)
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact (hs.unc F.key (by rw [hk]; simp) hu).1
      · have := hs.rxs; rw [hk] at this
        simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
        exact absurd (hxk.trans hx.symm) (this.1 k (List.mem_map.mp hk'))
    · refine he.setD rfl rfl (fun k hk => ?_) (Nat.le_refl _) (fun k hk => ?_)
      rotate_left
      · have : a.nd ≤ k := hk
        simp only [St.setD, St.emit]; rw [fset_ne _ _ (by omega)]; exact he.freshD k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inr ⟨d, hx, he.runD F.key (by simp [hr]) d hx⟩
      · exact .inl (by rw [hr]; exact List.mem_cons_of_mem _ hk)
  | pushE e w hw hd ht hc =>
    have hlt : e < a.ne := Nat.lt_of_not_le (fun h => by rw [(he.fresh e h).2.1] at hd; cases hd)
    have hno : ∀ k, k ∈ a.runs.map Run.key → k.rx ≠ .eff e := by
      intro k hk hx; have := he.run k hk e hx
      rcases hw with h | h | h
      · rw [this.2.2.2.2] at h; cases h
      · rw [this.2.2.2.1] at h; cases h
      · rw [h] at hk; cases hk
    constructor
    · have h1 := hs.push (x := .eff e) (b := true) hno (fun _ => hc)
      have h2 : view (pushE e w a) = { ({ view a with ks := ⟨a.nr, .eff e, none, true, false⟩ :: (view a).ks, nr := a.nr + 1 } : View V) with log := a.log ++ [.start e a.nr w] } := by
        show view (St.emit (St.setE _ e _) _) = _
        rw [emit_view, view_setE (by rfl)]; rfl
      rw [h2]
      refine h1.emit (ev := .start e a.nr w) ⟨by simp, by simp, by simp, by simp⟩ ?_
      refine h1.all_aborted (x := .eff e) hc (fun k hk' hxk => ?_)
      rcases List.mem_cons.mp hk' with rfl | hk'
      · rfl
      · exact absurd hxk (hno k hk')
    · refine he.setE e _ rfl rfl rfl rfl (fun k hk => ?_) ?_ ?_ ?_ (fun h => by omega)
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact .inr ⟨rfl, rfl, hlt⟩
        · exact .inl hk
      · intro h; cases h
      · intro h; cases h
      · intro _; exact ⟨ht, rfl, rfl⟩
  | getSig F rest hr hu hd =>
    have hk : (view a).ks = F.key :: rest.map Run.key := by simp [view, hr]
    unfold getSig; split
    · rename_i s hc
      exact ⟨hs.oldSig (k := F.key) (by rw [hk]; simp) hd hc, he.emit _⟩
    · rename_i hc
      constructor
      · have h1 := hs.newSig hk hu hd hc
        have h2 : view (St.emit { a with runs := { F with ctl := some a.nc } :: rest, nc := a.nc + 1, sigs := fset a.sigs a.nc {} } (.sig F.id F.rx a.nc))
            = { view a with ks := { F.key with ctl := some a.nc } :: rest.map Run.key, nc := a.nc + 1, ab := fset (view a).ab a.nc false, log := a.log ++ [.sig F.id F.rx a.nc] } := by
          unfold view St.emit; congr 1; funext s; by_cases h : s = a.nc
          · subst h; simp
          · simp [fset_ne _ _ h]
        rw [h2]; exact h1
      · refine ⟨he.pend, he.susp, ?_, he.fresh, ?_, he.freshD⟩
        · intro k hk' e hx
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact he.run F.key (by simp [hr]) e hx
          · exact he.run k (by rw [hr]; exact List.mem_cons_of_mem _ hk') e hx
        · intro k hk' e hx
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact he.runD F.key (by simp [hr]) e hx
          · exact he.runD k (by rw [hr]; exact List.mem_cons_of_mem _ hk') e hx
  | finish ht =>
    obtain ⟨F, rest, hr, hu⟩ := ht
    have hk : (view a).ks = F.key :: rest.map Run.key := by simp [view, hr]
    have hv : finish a = { a with runs := { F with done := true } :: rest }.emit (.fin F.id) := by unfold finish; rw [hr]
    rw [hv]; refine ⟨hs.finish hk hu, ⟨he.pend, he.susp, ?_, he.fresh, ?_, he.freshD⟩⟩
    · intro k hk' e hx
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact he.run F.key (by simp [hr]) e hx
      · exact he.run k (by rw [hr]; exact List.mem_cons_of_mem _ hk') e hx
    · intro k hk' e hx
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact he.runD F.key (by simp [hr]) e hx
      · exact he.runD k (by rw [hr]; exact List.mem_cons_of_mem _ hk') e hx
  | popRun ht =>
    obtain ⟨F, rest, hr, hu⟩ := ht
    have hk : (view a).ks = F.key :: rest.map Run.key := by simp [view, hr]
    have hv : popRun a = { a with runs := rest } := by unfold popRun; rw [hr]; rfl
    rw [hv]; refine ⟨hs.drop hk hu, ⟨he.pend, he.susp, ?_, he.fresh, ?_, he.freshD⟩⟩
    · exact fun k hk' => he.run k (by rw [hr]; exact List.mem_cons_of_mem _ hk')
    · exact fun k hk' => he.runD k (by rw [hr]; exact List.mem_cons_of_mem _ hk')
  | popD d ht =>
    obtain ⟨F, rest, hr, hx, hu, hdn, hcut⟩ := ht
    have hk : (view a).ks = F.key :: rest.map Run.key := by simp [view, hr]
    have hv : popD d a = { a with runs := rest }.setD d { a.ders d with ctl := F.ctl } := by unfold popD; rw [hr]
    have hlt := he.runD F.key (by simp [hr]) d hx
    rw [hv]; constructor
    · have h1 := hs.pop hk hu hdn (fun _ _ => hcut)
      have h2 : view ({ a with runs := rest }.setD d { a.ders d with ctl := F.ctl }) = { view a with ks := rest.map Run.key, ctl := fun z => if z = F.key.rx then F.key.ctl else (view a).ctl z } := by
        unfold view St.setD; congr 1; funext z; show _ = if z = F.rx then F.ctl else a.ctlOf z
        rw [hx]; cases z with
        | eff e => simp [St.ctlOf]
        | der k => by_cases h : k = d
                   · subst h; simp [St.ctlOf]
                   · simp [St.ctlOf, fset_ne _ _ h, h]
      rw [h2]; exact h1
    · refine he.setD rfl rfl (fun k hk => .inl (by rw [hr]; exact List.mem_cons_of_mem _ hk)) (Nat.le_refl _) (fun k hk => ?_)
      have : a.nd ≤ k := hk
      simp only [St.setD]; rw [fset_ne _ _ (by omega)]; exact he.freshD k hk
  | popE e td r ht =>
    obtain ⟨F, rest, hr, hx, hu, hdn⟩ := ht
    have hk : (view a).ks = F.key :: rest.map Run.key := by simp [view, hr]
    have hv : popE e td r a = { a with runs := rest }.setE e { a.effs e with ctl := F.ctl, td := td, ran := (a.effs e).ran || r } := by
      unfold popE; rw [hr]
    have hrun := he.run F.key (by simp [hr]) e hx
    rw [hv]; constructor
    · have h1 := hs.pop hk hu hdn (fun d hd => by rw [show F.key.rx = F.rx from rfl, hx] at hd; cases hd)
      have h2 : view ({ a with runs := rest }.setE e { a.effs e with ctl := F.ctl, td := td, ran := (a.effs e).ran || r }) = { view a with ks := rest.map Run.key, ctl := fun z => if z = F.key.rx then F.key.ctl else (view a).ctl z } := by
        unfold view St.setE; congr 1; funext z; show _ = if z = F.rx then F.ctl else a.ctlOf z
        rw [hx]; cases z with
        | der e => simp [St.ctlOf]
        | eff k => by_cases h : k = e
                   · subst h; simp [St.ctlOf]
                   · simp [St.ctlOf, fset_ne _ _ h, h]
      rw [h2]; exact h1
    · have hno : ¬ ∃ k, k ∈ rest.map Run.key ∧ k.rx = .eff e := by
        rintro ⟨k, hk', hxk⟩; have := hs.rxs; rw [hk] at this
        simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
        exact absurd (hxk.trans hx.symm) (this.1 k (List.mem_map.mp hk'))
      refine he.setE e _ rfl rfl rfl rfl (fun k hk => .inl (by rw [hr]; exact List.mem_cons_of_mem _ hk)) ?_ ?_ (fun h => absurd h hno) (fun h => by omega)
      · intro h; change (a.effs e).pending = true at h; rw [hrun.2.2.2.2] at h; cases h
      · intro h; change (a.effs e).susp = true at h; rw [hrun.2.2.2.1] at h; cases h
  | commitE e F ht =>
    obtain ⟨G, rest, hr, hx⟩ := ht
    have hrun := he.run G.key (by simp [hr]) e hx
    refine ⟨by unfold commitE; rw [view_setE (by rfl)]; exact hs, ?_⟩
    refine he.setE e _ rfl rfl rfl rfl (fun k hk => .inl hk) ?_ ?_ (fun _ => hrun.2.2) (fun h => by omega)
    · intro h; change (a.effs e).pending = true at h; rw [hrun.2.2.2.2] at h; cases h
    · intro h; change (a.effs e).susp = true at h; rw [hrun.2.2.2.1] at h; cases h
  | abortCtl x s w hc hw _ =>
    obtain ⟨r, h1, h2, h3⟩ := hs.rctl x s hc
    have huniq : ∀ z, a.ctlOf z = some s → z = x := by
      intro z hz; obtain ⟨r', g1, _⟩ := hs.rctl z s hz
      have := hs.uniq _ _ _ _ _ _ g1 h1; exact this.2 (this.1.mpr rfl)
    constructor
    · have hv : view (abortCtl x s w a) = { view a with ks := (view a).ks, ctl := fun z => if (view a).ctl z = some s then none else (view a).ctl z, ab := fset (view a).ab s true, log := a.log ++ [.abort s w] } := by
        have hsig : (fun t => (fset a.sigs s { a.sigs s with aborted := true } t).aborted) = fset (fun t => (a.sigs t).aborted) s true := by
          funext t; by_cases h : t = s
          · subst h; simp
          · simp [fset_ne _ _ h]
        cases x with
        | eff e =>
          unfold abortCtl view St.emit St.setE; simp only [hsig]; congr 1; funext z
          show _ = if a.ctlOf z = some s then none else a.ctlOf z
          by_cases hz : a.ctlOf z = some s
          · rw [ite_eq_left hz, huniq z hz]; simp [St.ctlOf]
          · rw [ite_eq_right hz]; cases z with
            | der k => rfl
            | eff k => have : k ≠ e := by rintro rfl; exact hz hc
                       simp [St.ctlOf, fset_ne _ _ this]
        | der e =>
          unfold abortCtl view St.emit St.setD; simp only [hsig]; congr 1; funext z
          show _ = if a.ctlOf z = some s then none else a.ctlOf z
          by_cases hz : a.ctlOf z = some s
          · rw [ite_eq_left hz, huniq z hz]; simp [St.ctlOf]
          · rw [ite_eq_right hz]; cases z with
            | eff k => rfl
            | der k => have : k ≠ e := by rintro rfl; exact hz hc
                       simp [St.ctlOf, fset_ne _ _ this]
      rw [hv]
      refine hs.abort h1 h2 h3 hw rfl (fun k hk => ⟨.inr hk, fun hks => ?_⟩) (fun k hk => .inr hk) (fun _ => rfl)
      obtain ⟨g1, _⟩ := hs.fctl k hk s hks
      have hid := (hs.uniq _ _ _ _ _ _ g1 h1)
      have hxk : k.rx = x := hid.2 (hid.1.mpr rfl)
      have hcl : k.called = true := by
        cases hkc : k.called with
        | true => rfl
        | false => rw [(hs.unc k hk hkc).1] at hks; cases hks
      have := hs.idle k hk hcl; rw [hxk] at this
      rw [show (view a).ctl x = a.ctlOf x from rfl, hc] at this; cases this
    · cases x with
      | der d =>
        refine InvE.emit (st := St.setD { a with sigs := _ } d { a.ders d with ctl := none }) ?_ _
        refine he.setD rfl rfl (fun k hk => .inl hk) (Nat.le_refl _) (fun k hk => ?_)
        have := he.freshD k hk
        by_cases h : k = d
        · subst h; simp only [St.setD, fset_same]; exact ⟨trivial, this.2⟩
        · simp only [St.setD, fset_ne _ _ h]; exact this
      | eff e =>
        refine InvE.emit (st := St.setE { a with sigs := _ } e { a.effs e with ctl := none }) ?_ _
        have hlt : e < a.ne := Nat.lt_of_not_le (fun h => by
          rw [show a.ctlOf (.eff e) = (a.effs e).ctl from rfl, (he.fresh e h).1] at hc; cases hc)
        refine he.setE e _ rfl rfl rfl rfl (fun k hk => .inl hk) ?_ ?_ ?_ (fun h => by omega)
        · intro h; have := he.pend e h; exact ⟨this.1, rfl, this.2.2⟩
        · exact he.susp e
        · rintro ⟨k, hk, hx⟩; exact (he.run k hk e hx).2.2
  | abortTop s w ht _ =>
    obtain ⟨F, rest, hr, hc, hdn, hw⟩ := ht
    have hk : (view a).ks = F.key :: rest.map Run.key := by simp [view, hr]
    obtain ⟨h1, h3⟩ := hs.fctl F.key (by rw [hk]; simp) s hc
    have h2 := (hs.fins F.key (by rw [hk]; simp)).mpr hdn
    have hid := hs.ids; rw [hk] at hid
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hid
    have hcl : F.called = true := by
      cases hkc : F.called with
      | true => rfl
      | false => rw [show F.done = false from (hs.unc F.key (by rw [hk]; simp) hkc).2] at hdn; cases hdn
    have hv : view (abortTop s w a) = { view a with ks := { F.key with ctl := none } :: rest.map Run.key, ctl := (view a).ctl, ab := fset (view a).ab s true, log := a.log ++ [.abort s w] } := by
      have hsig : (fun t => (fset a.sigs s { a.sigs s with aborted := true } t).aborted) = fset (fun t => (a.sigs t).aborted) s true := by
        funext t; by_cases h : t = s
        · subst h; simp
        · simp [fset_ne _ _ h]
      unfold abortTop view St.emit St.top; simp only [hsig, hr, onTop]; rfl
    constructor
    · rw [hv]; refine hs.abort h1 h2 h3 hw ?_ ?_ ?_ ?_
      · rw [hk]; rfl
      · intro k' hk'; rcases List.mem_cons.mp hk' with rfl | hk'
        · exact ⟨.inl rfl, by simp⟩
        · refine ⟨.inr (by rw [hk]; exact List.mem_cons_of_mem _ hk'), fun hks => ?_⟩
          obtain ⟨g1, _⟩ := hs.fctl k' (by rw [hk]; exact List.mem_cons_of_mem _ hk') s hks
          exact hid.1 k' (List.mem_map.mp hk') ((hs.uniq _ _ _ _ _ _ g1 h1).1.mpr rfl)
      · rw [hk]; intro k hk'; rcases List.mem_cons.mp hk' with rfl | hk'
        · exact .inl hc
        · exact .inr (List.mem_cons_of_mem _ hk')
      · intro z; split
        · rename_i hz
          obtain ⟨r', g1, _⟩ := hs.rctl z s hz
          have := hs.uniq _ _ _ _ _ _ g1 h1
          have hx : z = F.rx := this.2 (this.1.mpr rfl)
          rw [hx]; exact hs.idle F.key (by rw [hk]; simp) hcl
        · rfl
    · have hrm : (abortTop s w a).runs.map Run.key = { F.key with ctl := none } :: rest.map Run.key := by
        simp [hr, onTop]; rfl
      refine ⟨he.pend, he.susp, ?_, he.fresh, ?_, he.freshD⟩ <;> rw [hrm]
      · intro k hk' e hx
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact he.run F.key (by simp [hr]) e hx
        · exact he.run k (by rw [hr]; exact List.mem_cons_of_mem _ hk') e hx
      · intro k hk' e hx
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact he.runD F.key (by simp [hr]) e hx
        · exact he.runD k (by rw [hr]; exact List.mem_cons_of_mem _ hk') e hx
  | storeD d r =>
    have h1 : view (setVal cf d r a) = view a ∧ InvE (setVal cf d r a) := by
      unfold setVal; dsimp only; split
      · exact ⟨view_setD rfl, he.setD' d _ rfl (fun h => .inr (.inr (h.elim id id)))⟩
      · exact ⟨by rw [view_setD (by rfl)]; rfl, InvE.setD' (st := { a with wv := a.wv + 1 }) ⟨he.1, he.2, he.3, he.4, he.5, he.6⟩ d _ rfl (fun h => .inr (.inr (h.elim id id)))⟩
    unfold storeD
    exact ⟨by rw [emit_view, h1.1]; have := hs.dull (ev := .evald d) rfl
              rw [show (setVal cf d r a).log = (view (setVal cf d r a)).log from rfl, h1.1]; exact this, h1.2.emit _⟩
  | inertD d =>
    refine ⟨?_, by unfold inertD; exact (he.setD' d _ (by rfl) (fun h => by simp only [Bool.and_eq_true] at h; exact .inr (h.imp And.right And.right))).emit _⟩
    unfold inertD; rw [emit_view, view_setD (by rfl)]; exact hs.dull (ev := .inert d) rfl
  | setClean d =>
    refine ⟨?_, by unfold setClean; refine InvE.emit (he.setD' d _ ?_ ?_) _; exact rfl; exact fun h => .inr h⟩
    unfold setClean; rw [emit_view, view_setD (by rfl)]; exact hs.dull (ev := .checked d) rfl
  | setStale k hlt => exact ⟨by unfold setStale; rw [view_setD (by rfl)]; exact hs, he.setD' k _ rfl (fun _ => .inl hlt)⟩
  | disc k hc =>
    constructor
    · unfold disconnect; rw [emit_view, view_setD (by rfl)]
      refine hs.disc (cut' := (cutRun k a).cut) hc (fun r hr => ?_) (fun j hj hx hn => ?_)
      · exact List.mem_append_right _ hr
      · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hj
        refine List.mem_append_left _ (List.mem_map.mpr ⟨F, List.mem_filter.mpr ⟨hF, ?_⟩, rfl⟩)
        have hx' : F.rx = .der k := hx
        have hn' : F.ctl ≠ none := hn
        cases hct : F.ctl with
        | none => exact absurd hct hn'
        | some _ => simp [hx']
    · unfold disconnect; refine InvE.emit (InvE.setD' (st := cutRun k a) ⟨he.1, he.2, he.3, he.4, he.5, he.6⟩ k _ ?_ ?_) _
      · rfl
      · exact fun h => .inr h
  | untd e =>
    refine ⟨by rw [view_setE (by rfl)]; exact hs, he.setE e _ rfl rfl rfl rfl (fun k hk => .inl hk) ?_ ?_ ?_ ?_⟩
    · intro h; exact ⟨rfl, (he.pend e h).2⟩
    · intro h; exact ⟨rfl, (he.susp e h).2⟩
    · rintro ⟨k, hk, hx⟩; exact ⟨rfl, (he.run k hk e hx).2.2.2⟩
    · intro h; have := he.fresh e h; exact ⟨this.1, this.2.1, rfl, this.2.2.2⟩
  | susp e hg =>
    have hno : ¬ ∃ k, k ∈ a.runs.map Run.key ∧ k.rx = .eff e := by
      rintro ⟨k, hk, hx⟩; obtain ⟨g1, _, g2, _⟩ := he.run k hk e hx
      have := hs.idle k hk g1; rw [hx, show (view a).ctl (.eff e) = (a.effs e).ctl from rfl] at this
      rw [g2, this] at hg; rcases hg with h | h <;> cases h
    refine ⟨by rw [view_setE (by rfl)]; exact hs, he.setE e _ rfl rfl rfl rfl (fun k hk => .inl hk) (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h hno) ?_⟩
    intro h; have := he.fresh e h; rw [this.1, this.2.2.1] at hg; rcases hg with h | h <;> cases h
  | clearDeps e _ =>
    refine ⟨by unfold clearDeps; rw [view_setE (by rfl)]; exact hs, he.setE e _ rfl rfl rfl rfl (fun k hk => .inl hk) ?_ ?_ ?_ ?_⟩
    · intro h; have := he.pend e h; exact ⟨this.1, this.2.1, rfl, this.2.2.2⟩
    · intro h; exact ⟨(he.susp e h).1, rfl⟩
    · rintro ⟨k, hk, hx⟩; exact (he.run k hk e hx).2.2
    · intro h; have := he.fresh e h; exact ⟨this.1, this.2.1, this.2.2.1, rfl, this.2.2.2.2⟩
  | kill e =>
    refine ⟨by rw [view_setE (by rfl)]; exact hs, he.setE e _ rfl rfl rfl rfl (fun k hk => .inl hk) ?_ ?_ ?_ ?_⟩
    · intro h; have := he.pend e h; exact ⟨this.1, this.2.1, rfl, this.2.2.2⟩
    · intro h; exact ⟨(he.susp e h).1, rfl⟩
    · rintro ⟨k, hk, hx⟩; exact (he.run k hk e hx).2.2
    · intro h; have := he.fresh e h; exact ⟨this.1, rfl, this.2.2.1, rfl, this.2.2.2.2⟩

theorem Steps.inv {a b : St V} (h : Steps cf fl a b) (ha : Inv a) : Inv b := h.keep (fun _ _ => mic_inv) ha

end SvelteReactivity.Pkg07Reactivity05
