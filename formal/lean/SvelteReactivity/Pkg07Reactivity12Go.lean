/-
  Annex D.1, package 07-reactivity-12: every operation of the machine keeps the invariant `Inv`, extends the log, and ends
  every run that it starts (`go_step`).

  Clause references: those of `Pkg07Reactivity12Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity12Signals

namespace SvelteReactivity.Pkg07Reactivity12

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V}

/-- The runs in progress: their numbers, their reactions, and whether their functions have returned. -/
def shape (st : St V) : List (Nat × Rx × Bool) := st.runs.map fun F => (F.id, F.rx, F.done)

/-- `b` is a state after `a`: nothing is forgotten, and the invariant holds. -/
structure Ok (a b : St V) : Prop where
  ne : a.ne ≤ b.ne
  nd : a.nd ≤ b.nd
  lg : a.log <+: b.log
  inv : Inv (view b)

/-- If the invariant holds in `a`, then `b` is a state after `a` in which the same runs are in progress. -/
def Step (a b : St V) : Prop := Inv (view a) → Ok a b ∧ shape b = shape a

theorem step_ite {p : Prop} [Decidable p] {a b c : St V} (h1 : p → Step a b) (h2 : ¬ p → Step a c) : Step a (if p then b else c) := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem step_ite1 {p : Prop} [Decidable p] {a : St V} {b c : Res V} (h1 : p → Step a b.1) (h2 : ¬ p → Step a c.1) :
    Step a (if p then b else c).1 := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem Ok.trans {a b c : St V} (h : Ok a b) (h' : Ok b c) : Ok a c :=
  ⟨Nat.le_trans h.ne h'.ne, Nat.le_trans h.nd h'.nd, h.lg.trans h'.lg, h'.inv⟩

theorem Ok.refl {a : St V} (h : Inv (view a)) : Ok a a := ⟨Nat.le_refl _, Nat.le_refl _, List.prefix_refl _, h⟩

theorem Step.refl (a : St V) : Step a a := fun h => ⟨.refl h, rfl⟩

theorem Step.trans {a b c : St V} (h : Step a b) (h' : Step b c) : Step a c := fun hi =>
  ⟨(h hi).1.trans (h' (h hi).1.inv).1, (h' (h hi).1.inv).2.trans (h hi).2⟩

/-- `?`: the operation `f` follows a normal completion. -/
theorem step_then {a : St V} {r : Res V} {f : Out V → St V → Res V} (h : Step a r.1)
    (hf : ∀ o, r.2 = .ok o → Ok a r.1 → Step r.1 (f o r.1).1) : Step a (andThen r f).1 := by
  intro hi
  obtain ⟨st, x | o⟩ := r
  · exact h hi
  · exact (h.trans (hf o rfl (h hi).1)) hi

/-- The operation `t` follows. -/
theorem after {Q : Task V → St V → Prop} {rec : Task V → St V → Res V} (hr : ∀ t st, Q t st → Step st (rec t st).1) {a b : St V} {t : Task V}
    (h : Step a b) (hp : Q t b) : Step a (rec t b).1 := h.trans (hr t b hp)

/-! ### Views of the primitive changes -/

theorem shape_view {a b : St V} (h : (view b).ks = (view a).ks) : shape b = shape a := by
  have : ∀ st : St V, shape st = (view st).ks.map fun k => (k.id, k.rx, k.fin) := by
    intro st; simp only [shape, view, List.map_map]; rfl
  rw [this, this, h]

theorem step_view {a b : St V} (h : view b = view a) : Step a b := by
  intro hi
  refine ⟨⟨?_, ?_, ?_, h ▸ hi⟩, shape_view (by rw [h])⟩
  · have := congrArg View.ne h; simp only [view] at this; omega
  · have := congrArg View.nd h; simp only [view] at this; omega
  · have := congrArg View.log h; simp only [view] at this; rw [this]; exact List.prefix_refl _

/-- A change that records one event. -/
theorem step_ev {a b : St V} {v : View V} {l : List (Ev V)} (hv : view b = v) (hl : v.log = a.log ++ l) (hk : v.ks = (view a).ks)
    (hn : v.ne = a.ne) (hd : v.nd = a.nd) (hi : Inv (view a) → Inv v) : Step a b := by
  subst hv
  intro h
  refine ⟨⟨Nat.le_of_eq hn.symm, Nat.le_of_eq hd.symm, ?_, hi h⟩, shape_view hk⟩
  exact ⟨l, hl.symm⟩

theorem step_emit (st : St V) (ev : Ev V) (hq : quiet ev = true) : Step st (st.emit ev) :=
  step_ev (v := { view st with log := st.log ++ [ev] }) rfl rfl rfl rfl rfl (fun h => inv_quiet h ev hq)

theorem emit_after {a b : St V} {ev : Ev V} (h : Step a b) (hq : quiet ev = true) : Step a (b.emit ev) := h.trans (step_emit b ev hq)

theorem view_setE (st : St V) (e : Nat) (r : ER V) (h1 : r.ctl = (st.effs e).ctl) (h2 : r.dead = (st.effs e).dead)
    (h3 : r.tk = (st.effs e).tk) (h4 : r.td = (st.effs e).td) : view (st.setE e r) = view st := by
  simp only [view, St.setE, View.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x; cases x <;> simp only [St.ctlOf, fset]; split <;> simp_all
  all_goals (funext x; simp only [fset]; split <;> simp_all)

theorem view_setD (st : St V) (d : Nat) (r : DR V) (h1 : r.ctl = (st.ders d).ctl) : view (st.setD d r) = view st := by
  simp only [view, St.setD, View.mk.injEq, true_and, and_true]
  funext x; cases x <;> simp only [St.ctlOf, fset]; split <;> simp_all

theorem view_top (st : St V) (f : Run → Run) (h : ∀ F, keyOf (f F) = keyOf F) : view (st.top f) = view st := by
  simp only [view, St.top, View.mk.injEq, true_and, and_true]
  refine ⟨?_, rfl⟩
  cases st.runs with
  | nil => rfl
  | cons F rest => simp [Pkg07Reactivity05.onTop, h]

theorem step_setE (st : St V) (e : Nat) (r : ER V) (h1 : r.ctl = (st.effs e).ctl) (h2 : r.dead = (st.effs e).dead)
    (h3 : r.tk = (st.effs e).tk) (h4 : r.td = (st.effs e).td) : Step st (st.setE e r) := step_view (view_setE st e r h1 h2 h3 h4)

theorem step_setD (st : St V) (d : Nat) (r : DR V) (h1 : r.ctl = (st.ders d).ctl) : Step st (st.setD d r) :=
  step_view (view_setD st d r h1)

theorem track_step (s : Sig) (st : St V) : Step st (track s st) := step_view (view_top _ _ fun _ => rfl)
theorem stampS_step (s : Sig) (st : St V) : Step st (stampS s st) := step_view (view_top _ _ fun _ => rfl)

theorem ownS_step (tr : Bool) (s : Sig) (st : St V) : Step st (ownS tr s st) := by
  unfold ownS; split
  · exact step_view (view_top _ _ fun _ => rfl)
  · exact .refl _

theorem assignSrc_step (ae : Option Nat) (td : Bool) (i : Nat) (v : V) (st : St V) : Step st (assignSrc cf ae td i v st) := by
  unfold assignSrc; split
  · exact step_view rfl
  · have h : Step st { st with
        sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1
        ders := fun d => { st.ders d with clean := (st.ders d).clean && !st.touches i (st.nd + 1) d }
        effs := fun e => { st.effs e with fresh := (st.effs e).fresh && (!st.touchesE i e || (decide (ae = some e) && st.running e)) }
        due := st.due || st.marks ae i
        batch := fset st.batch i (some ((st.batch i).getD (st.sval i)))
        view := if td then fset st.view i none else st.view } := by
      apply step_view
      simp only [view, View.mk.injEq, true_and, and_true]
      funext x; cases x <;> rfl
    exact (emit_after h rfl)

theorem newSrc_step (tr : Bool) (v : V) (st : St V) : Step st (newSrc tr v st) :=
  .trans (step_view (b := { st with sval := fset st.sval st.ns v, ns := st.ns + 1 }) rfl) (ownS_step _ _ _)

theorem newDer_step (tr : Bool) (fn : Prog V) (ae : Option Nat) (st : St V) : Step st (newDer tr fn ae st) := by
  refine .trans (b := { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 }) ?_ (ownS_step _ _ _)
  intro h
  have hv : view { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 } =
      { view st with nd := (view st).nd + 1, ctl := upd (view st).ctl (.der (view st).nd) none } := by
    simp only [view, View.mk.injEq, true_and, and_true]
    funext x
    cases x with
    | eff e => simp [St.ctlOf, upd]
    | der d => simp only [St.ctlOf, upd, fset, Pkg07Reactivity05.Rx.der.injEq]; split <;> simp_all
  exact ⟨⟨Nat.le_refl _, Nat.le_succ _, List.prefix_refl _, hv ▸ inv_newD h⟩, rfl⟩

theorem addOwned_step (ar : Option Rx) (kind : EKind) (e : Nat) (st : St V) : Step st (addOwned ar kind e st) := by
  unfold addOwned; split
  · split
    · exact .refl _
    · exact step_setD _ _ _ rfl
  · exact .refl _

theorem newEff_step (kind : EKind) (fn : Prog V) (h : Err V → Prog V) (ae : Option Nat) (st : St V) :
    Step st (newEff kind fn h ae st) := by
  intro hi
  have hv : view (newEff kind fn h ae st) = { view st with ne := (view st).ne + 1, ctl := upd (view st).ctl (.eff (view st).ne) none, dd := upd (view st).dd (view st).ne false, tk := upd (view st).tk (view st).ne false, td := upd (view st).td (view st).ne false } := by
    simp only [view, newEff, View.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext x
      cases x with
      | eff e => simp only [St.ctlOf, upd, fset, Pkg07Reactivity05.Rx.eff.injEq]; split <;> simp_all
      | der d => simp [St.ctlOf, upd]
    all_goals (funext x; simp only [upd, fset]; split <;> simp_all)
  exact ⟨⟨Nat.le_succ _, Nat.le_refl _, List.prefix_refl _, hv ▸ inv_newE hi⟩, rfl⟩

theorem attach_step (p : Option Nat) (e : Nat) (st : St V) : Step st (attach p e st) := by
  unfold attach; split
  · exact step_setE _ _ _ rfl rfl rfl rfl
  · exact .refl _

theorem view_abortIf {x : Rx} {w : AWhy} {st : St V} {s : Nat} (h : st.ctlOf x = some s) :
    view (abortIf x w st) = { view st with log := (view st).log ++ [.abort s w], ctl := upd (view st).ctl x none, ab := upd (view st).ab s true } := by
  unfold abortIf
  rw [h]
  cases x with
  | eff e =>
    simp only [view, markAb, St.emit, St.setCtl, St.setE, View.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext x; cases x with
      | eff e' => simp only [St.ctlOf, upd, fset, Pkg07Reactivity05.Rx.eff.injEq]; split <;> simp_all
      | der d => simp [St.ctlOf, upd]
    all_goals (funext x; simp only [upd, fset]; split <;> simp_all)
  | der d =>
    simp only [view, markAb, St.emit, St.setCtl, St.setD, View.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · funext x; cases x with
      | der e' => simp only [St.ctlOf, upd, fset, Pkg07Reactivity05.Rx.der.injEq]; split <;> simp_all
      | eff d => simp [St.ctlOf, upd]
    · funext x; simp only [upd, fset]; split <;> simp_all

theorem abortIf_step (x : Rx) (w : AWhy) (st : St V) : Step st (abortIf x w st) := by
  cases h : st.ctlOf x with
  | none => unfold abortIf; rw [h]; exact .refl _
  | some s => exact step_ev (view_abortIf h) rfl rfl rfl rfl (fun hi => inv_abort hi x s w h)

theorem abortIf_ctl (x : Rx) (w : AWhy) (st : St V) : (abortIf x w st).ctlOf x = none := by
  cases h : st.ctlOf x with
  | none => unfold abortIf; rw [h]; exact h
  | some s =>
    have := congrArg (fun v => v.ctl x) (view_abortIf (w := w) h)
    simpa [view, upd] using this

/-- An abort changes neither the runs nor which effects are destroyed. -/
theorem abortIf_same (x : Rx) (w : AWhy) (st : St V) : (view (abortIf x w st)).ks = (view st).ks ∧
    (view (abortIf x w st)).dd = (view st).dd ∧ (view (abortIf x w st)).tk = (view st).tk ∧ (view (abortIf x w st)).ne = (view st).ne ∧
    (view (abortIf x w st)).nd = (view st).nd := by
  cases h : st.ctlOf x with
  | none => unfold abortIf; rw [h]; simp
  | some s => rw [view_abortIf h]; simp

theorem abortIf_runs (x : Rx) (w : AWhy) (st : St V) : (abortIf x w st).runs = st.runs := by
  unfold abortIf; split
  · rfl
  · cases x <;> rfl

/-- The runs in progress after the start of a run. -/
theorem startE_ok (e : Nat) (w : Why) (st : St V) (hi : Inv (view st)) (h1 : (st.effs e).dead = false) (h2 : (st.effs e).tk = false) :
    Ok st (startE e w st) ∧ shape (startE e w st) = (st.nr, .eff e, false) :: shape st := by
  obtain ⟨ha, hs⟩ := abortIf_step (.eff e) .rerun st hi
  obtain ⟨-, hd, ht, -, -⟩ := abortIf_same (.eff e) .rerun st
  have hr := abortIf_runs (.eff e) .rerun st
  have hn : (abortIf (.eff e) .rerun st).nr = st.nr := by unfold abortIf; split <;> rfl
  have hc := abortIf_ctl (.eff e) .rerun st
  revert ha hs hd ht hr hn hc
  unfold startE
  generalize abortIf (.eff e) .rerun st = a
  intro ha hs hd ht hr hn hc
  have hv : view (((pushRun (.eff e) a).setE e { a.effs e with pending := false, susp := false, fresh := true }).emit (.start e a.nr w)) =
      { view a with log := (view a).log ++ [.start e (view a).nr w], ks := ⟨(view a).nr, .eff e, none, false⟩ :: (view a).ks, nr := (view a).nr + 1 } := by
    have := view_setE (pushRun (.eff e) a) e { a.effs e with pending := false, susp := false, fresh := true } rfl rfl rfl rfl
    have h3 : ∀ (y : St V) ev, view (y.emit ev) = { view y with log := (view y).log ++ [ev] } := fun _ _ => rfl
    rw [h3, this]; rfl
  have hi' := inv_push ha.inv (.eff e) (.start e (view a).nr w) hc (.inl ⟨e, w, rfl, rfl, by rw [hd]; exact h1, by rw [ht]; exact h2⟩)
  refine ⟨ha.trans ⟨Nat.le_refl _, Nat.le_refl _, ⟨_, rfl⟩, hv ▸ hi'⟩, ?_⟩
  rw [← hs, ← hn]; rfl

theorem startD_ok (d : Nat) (st : St V) (hi : Inv (view st)) (h1 : d < st.nd) :
    Ok st (startD d st) ∧ shape (startD d st) = (st.nr, .der d, false) :: shape st := by
  obtain ⟨ha, hs⟩ := abortIf_step (.der d) .rerun st hi
  have hn : (abortIf (.der d) .rerun st).nr = st.nr := by unfold abortIf; split <;> rfl
  have hc := abortIf_ctl (.der d) .rerun st
  have hd := (abortIf_same (.der d) .rerun st).2.2.2.2
  revert ha hs hn hc hd
  unfold startD
  generalize abortIf (.der d) .rerun st = a
  intro ha hs hn hc hd
  have hv : view (((pushRun (.der d) a).setD d { a.ders d with redo := false }).emit (.eval d a.nr)) =
      { view a with log := (view a).log ++ [.eval d (view a).nr], ks := ⟨(view a).nr, .der d, none, false⟩ :: (view a).ks, nr := (view a).nr + 1 } := by
    have := view_setD (pushRun (.der d) a) d { a.ders d with redo := false } rfl
    have h3 : ∀ (y : St V) ev, view (y.emit ev) = { view y with log := (view y).log ++ [ev] } := fun _ _ => rfl
    rw [h3, this]; rfl
  have hi' := inv_push ha.inv (.der d) (.eval d (view a).nr) hc (.inr ⟨d, rfl, rfl, by rw [hd]; exact h1⟩)
  refine ⟨ha.trans ⟨Nat.le_refl _, Nat.le_refl _, ⟨_, rfl⟩, hv ▸ hi'⟩, ?_⟩
  rw [← hs, ← hn]; rfl

theorem getSig_step (F : Run) (rest : List Run) (st : St V) (hr : st.runs = F :: rest) (hf : F.done = false) :
    Step st (getSig F rest st).2 := by
  have hk : (view st).ks = keyOf F :: rest.map keyOf := by simp [view, hr]
  unfold getSig
  cases hc : F.ctl with
  | some s =>
    dsimp only
    exact step_ev (v := { view st with log := (view st).log ++ [.sig F.id F.rx s] }) rfl rfl rfl rfl rfl
      (fun h => inv_sigOld h (keyOf F) _ s hk hf hc)
  | none =>
    intro h
    have hi := inv_sigNew h (keyOf F) _ hk hf hc
    have hv : view (({ st with runs := { F with ctl := some st.nc } :: rest, nc := st.nc + 1, sigs := fset st.sigs st.nc {} } : St V).emit (.sig F.id F.rx st.nc)) =
        { view st with log := (view st).log ++ [.sig (keyOf F).id (keyOf F).rx (view st).nc], ks := { keyOf F with ctl := some (view st).nc } :: rest.map keyOf, nc := (view st).nc + 1, ab := upd (view st).ab (view st).nc false } := by
      simp only [view, St.emit, View.mk.injEq, List.map_cons, keyOf, true_and, and_true]
      refine ⟨rfl, ?_⟩
      funext x; simp only [upd, fset]; split <;> simp_all
    refine ⟨⟨Nat.le_refl _, Nat.le_refl _, ⟨_, rfl⟩, hv ▸ hi⟩, ?_⟩
    simp [shape, St.emit, hr]

theorem addListener_step (s : Nat) (p : Prog V) (st : St V) : Step st (addListener s p st) := by
  unfold addListener; split
  · exact .refl _
  · apply step_view
    simp only [view, View.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · funext x; cases x <;> rfl
    · funext x; simp only [fset]; split <;> simp_all

theorem finish_ok {st : St V} {i : Nat} {x : Rx} {b : Bool} {S : List (Nat × Rx × Bool)} (hi : Inv (view st)) (hs : shape st = (i, x, b) :: S) :
    Ok st (finish st) ∧ shape (finish st) = (i, x, true) :: S := by
  unfold finish shape at *
  cases hr : st.runs with
  | nil => simp [hr] at hs
  | cons F rest =>
    simp only [hr, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hs
    have hk : (view st).ks = keyOf F :: rest.map keyOf := by simp [view, hr]
    refine ⟨⟨Nat.le_refl _, Nat.le_refl _, ⟨_, rfl⟩, inv_fin hi (keyOf F) _ hk⟩, ?_⟩
    simp [St.emit, hs]

theorem view_setCtl_none {st : St V} {x : Rx} (h : st.ctlOf x = none) : view (st.setCtl x none) = view st := by
  cases x with
  | eff e => exact view_setE _ _ _ h.symm rfl rfl rfl
  | der d => exact view_setD _ _ _ h.symm

theorem view_setCtl (st : St V) (x : Rx) (c : Option Nat) : view (st.setCtl x c) = { view st with ctl := upd (view st).ctl x c } := by
  cases x with
  | eff e =>
    simp only [view, St.setCtl, St.setE, View.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext x; cases x with
      | eff e' => simp only [St.ctlOf, upd, fset, Pkg07Reactivity05.Rx.eff.injEq]; split <;> simp_all
      | der d => simp [St.ctlOf, upd]
    all_goals (funext x; simp only [fset]; split <;> simp_all)
  | der d =>
    simp only [view, St.setCtl, St.setD, View.mk.injEq, true_and, and_true]
    funext x; cases x with
    | der e' => simp only [St.ctlOf, upd, fset, Pkg07Reactivity05.Rx.der.injEq]; split <;> simp_all
    | eff d => simp [St.ctlOf, upd]

/-- The innermost run, whose function has returned, ends. If its effect was destroyed, no controller is left. -/
theorem endRun_ok {st : St V} {i : Nat} {x : Rx} {S : List (Nat × Rx × Bool)} (hi : Inv (view st)) (hs : shape st = (i, x, true) :: S) :
    Ok st (endRun st) ∧ shape (endRun st) = S ∧
      ∀ e, x = .eff e → ((endRun st).effs e).dead = true → ((endRun st).effs e).ctl = none := by
  unfold endRun shape at *
  cases hr : st.runs with
  | nil => simp [hr] at hs
  | cons F rest =>
    simp only [hr, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hs
    obtain ⟨⟨-, hx, hf⟩, hS⟩ := hs
    obtain ⟨ha, -⟩ := abortIf_step F.rx .over st hi
    obtain ⟨hks, hd, ht, -, -⟩ := abortIf_same F.rx .over st
    have hc := abortIf_ctl F.rx .over st
    have hk : (view (abortIf F.rx .over st)).ks = keyOf F :: rest.map keyOf := by rw [hks]; simp [view, hr]
    have hkl : ∀ e, F.rx = .eff e → st.killed F = false → (st.effs e).dead = false ∧ (st.effs e).tk = false := by
      intro e he hk
      simp only [St.killed, he] at hk
      simp_all
    revert ha hd ht hc hk
    dsimp only
    generalize abortIf F.rx .over st = a
    intro ha hd ht hc hk
    have h3 : ∀ (y : St V) ev, view (y.emit ev) = { view y with log := (view y).log ++ [ev] } := fun _ _ => rfl
    have hsh : ∀ (y : St V) c ev, ((y.setCtl F.rx c).emit ev).runs = y.runs := by
      intro y c ev; cases F.rx <;> rfl
    have hctl : ∀ (y : St V) c ev e, F.rx = .eff e → (((y.setCtl F.rx c).emit ev).effs e).ctl = c := by
      intro y c ev e he; rw [he]; simp [St.setCtl, St.setE, St.emit]
    have hdd : ∀ (y : St V) c ev, (view ((y.setCtl F.rx c).emit ev)).dd = (view y).dd := by
      intro y c ev; rw [h3, view_setCtl]
    refine ⟨?_, ?_, ?_⟩
    · refine ha.trans ?_
      cases hkk : st.killed F with
      | false =>
        have hv : view ((({ a with runs := rest } : St V).setCtl F.rx F.ctl).emit (.done F.id F.rx)) =
            { view a with log := (view a).log ++ [.done (keyOf F).id (keyOf F).rx], ks := rest.map keyOf, ctl := upd (view a).ctl (keyOf F).rx (keyOf F).ctl } := by
          rw [h3, view_setCtl]; rfl
        have hi' := inv_keep ha.inv (keyOf F) _ hk hf hc (fun e he => by rw [hd, ht]; exact hkl e he hkk)
        rw [← hv] at hi'
        exact ⟨by have := congrArg View.ne hv; simp only [view] at this; exact Nat.le_of_eq this.symm,
          by have := congrArg View.nd hv; simp only [view] at this; exact Nat.le_of_eq this.symm,
          ⟨[.done F.id F.rx], by have := congrArg View.log hv; exact this.symm⟩, hi'⟩
      | true =>
        cases hcc : F.ctl with
        | none =>
          have hv : view ((({ a with runs := rest } : St V).setCtl F.rx none).emit (.done F.id F.rx)) =
              { view a with log := (view a).log ++ [.done (keyOf F).id (keyOf F).rx], ks := rest.map keyOf } := by
            rw [h3, view_setCtl_none (by exact hc)]; rfl
          have hi' := inv_kill ha.inv (keyOf F) _ hk hf hc hcc
          rw [← hv] at hi'
          simp only [abortOwn, hcc, ite_true]
          exact ⟨by have := congrArg View.ne hv; simp only [view] at this; exact Nat.le_of_eq this.symm,
            by have := congrArg View.nd hv; simp only [view] at this; exact Nat.le_of_eq this.symm,
            ⟨[.done F.id F.rx], by have := congrArg View.log hv; exact this.symm⟩, hi'⟩
        | some s =>
          have hv : view ((({ markAb s .late a with runs := rest } : St V).setCtl F.rx none).emit (.done F.id F.rx)) =
              { view a with log := (view a).log ++ [.abort s .late] ++ [.done (keyOf F).id (keyOf F).rx], ks := rest.map keyOf, ab := upd (view a).ab s true } := by
            rw [h3, view_setCtl_none (by exact hc)]
            simp only [view, markAb, St.emit, View.mk.injEq, true_and, and_true, keyOf]
            refine ⟨?_, ?_⟩
            · funext x; cases x <;> rfl
            · funext x; simp only [upd, fset]; split <;> simp_all
          have hi' := inv_late ha.inv (keyOf F) _ s hk hf hc hcc
          rw [← hv] at hi'
          simp only [abortOwn, hcc, ite_true]
          exact ⟨by have := congrArg View.ne hv; simp only [view] at this; exact Nat.le_of_eq this.symm,
            by have := congrArg View.nd hv; simp only [view] at this; exact Nat.le_of_eq this.symm,
            ⟨[.abort s .late, .done F.id F.rx], by have := congrArg View.log hv; simp only [List.append_assoc] at this; exact this.symm⟩, hi'⟩
    · rw [hsh]; exact hS
    · intro e he
      have he' : F.rx = .eff e := hx.trans he
      rw [hctl _ _ _ e he']
      intro hde
      have := congrFun (hdd { abortOwn F (st.killed F) a with runs := rest } (if st.killed F then none else F.ctl) (.done F.id F.rx)) e
      have h5 : (view ({ abortOwn F (st.killed F) a with runs := rest } : St V)).dd = (view a).dd := by
        unfold abortOwn; split <;> rfl
      rw [h5, hd] at this
      cases hkk : st.killed F with
      | true => rfl
      | false =>
        have h6 := (hkl e he' hkk).1
        simp only [view] at this
        rw [this, h6] at hde
        cases hde

theorem view_setTd (st : St V) (e : Nat) (r : ER V) (b : Bool) (h1 : r.ctl = (st.effs e).ctl) (h2 : r.dead = (st.effs e).dead)
    (h3 : r.tk = (st.effs e).tk) (h4 : r.td.isSome = b) : view (st.setE e r) = { view st with td := upd (view st).td e b } := by
  simp only [view, St.setE, View.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x; cases x <;> simp only [St.ctlOf, fset]; split <;> simp_all
  all_goals (funext x; simp only [upd, fset]; split <;> simp_all)

/-- The end of a run of effect `e`, with the function that it returned. -/
theorem endE_ok {st : St V} {i e : Nat} {S : List (Nat × Rx × Bool)} (td : Option (Prog V)) (ran : Bool) (hi : Inv (view st))
    (hs : shape st = (i, .eff e, true) :: S) : Ok st (storeTd e td ran (endRun st)) ∧ shape (storeTd e td ran (endRun st)) = S := by
  obtain ⟨h1, h2, h3⟩ := endRun_ok hi hs
  have hv := view_setTd (endRun st) e { (endRun st).effs e with td := td, ran := ((endRun st).effs e).ran || ran } td.isSome rfl rfl rfl rfl
  have hi' := inv_setTd h1.inv e td.isSome (fun _ => h3 e rfl)
  exact ⟨h1.trans ⟨Nat.le_refl _, Nat.le_refl _, List.prefix_refl _, by unfold storeTd; rw [hv]; exact hi'⟩, h2⟩

theorem busy_step (l : List Nat) (st : St V) : Step st { st with busy := l } := step_view rfl

theorem setVal_step (d : Nat) (r : Except (Err V) V) (st : St V) : Step st (setVal cf d r st) := by
  unfold setVal; dsimp only; split
  · exact step_setD _ _ _ rfl
  · exact .trans (step_view (b := { st with wv := st.wv + 1 }) rfl) (step_setD _ _ _ rfl)

theorem storeD_step (d : Nat) (r : Except (Err V) V) (st : St V) : Step st (storeD cf d r st) :=
  (emit_after (setVal_step d r st) rfl)

theorem addReact_step (rx : Rx) (s : Sig) (st : St V) : Step st (addReact rx s st) := by
  unfold addReact; split
  · exact .refl _
  · split
    · exact .refl _
    · exact step_setD _ _ _ rfl

theorem addReacts_step (rx : Rx) (ss : List Sig) (st : St V) : Step st (addReacts rx ss st) := by
  unfold addReacts
  induction ss generalizing st with
  | nil => exact .refl _
  | cons s ss ih => exact (addReact_step rx s st).trans (ih _)

theorem staleIf_step (k : Nat) (st : St V) : Step st (staleIf k st) := by
  unfold staleIf; split
  · exact step_setD _ _ _ rfl
  · exact .refl _

theorem staleLate_step (k : Nat) (F : Run) (st : St V) : Step st (staleLate k F st) := by
  unfold staleLate; split
  · exact step_setD _ _ _ rfl
  · exact .refl _

theorem cutRun_step (x : Rx) (st : St V) : Step st (cutRun x st) := step_view rfl
theorem disconnect_step (k : Nat) (st : St V) : Step st (disconnect k st) := (emit_after (step_setD _ _ _ rfl) rfl)
theorem connect_step (k : Nat) (st : St V) : Step st (connect k st) := (emit_after (step_setD _ _ _ rfl) rfl)

theorem takeTd_step (e : Nat) (st : St V) (h : (st.effs e).td.isSome = true) : Step st (takeTd e st) := by
  refine step_ev (v := { view st with log := (view st).log ++ [.td e], td := upd (view st).td e false }) ?_ rfl rfl rfl rfl (fun hi => inv_td hi e h)
  have h3 : ∀ (y : St V) ev, view (y.emit ev) = { view y with log := (view y).log ++ [ev] } := fun _ _ => rfl
  unfold takeTd
  rw [h3, view_setTd st e { st.effs e with td := none } false rfl rfl rfl rfl]

theorem suspE_step (e : Nat) (st : St V) : Step st (suspE e st) := by
  refine .trans (b := st.setE e { st.effs e with td := none, deps := [], kids := [], pending := false, susp := true }) ?_ (step_emit _ _ rfl)
  exact step_ev (l := []) (view_setTd st e _ false rfl rfl rfl rfl) (List.append_nil _).symm rfl rfl rfl (fun hi => inv_setTd hi e false nofun)

theorem beginDestroy_step (e : Nat) (st : St V) : Step st (beginDestroy e st) :=
  (emit_after (step_setE _ _ _ rfl rfl rfl rfl) rfl)

theorem takeKid_step (p e : Nat) (st : St V) (he : e < st.ne) : Step st (takeKid p e st) := by
  intro hi
  obtain ⟨ha, hs⟩ := abortIf_step (.eff e) (.kid p e) st hi
  have hc := abortIf_ctl (.eff e) (.kid p e) st
  revert ha hs hc
  unfold takeKid
  generalize abortIf (.eff e) (.kid p e) st = a
  intro ha hs hc
  have hv : view ((a.setE e { a.effs e with tk := true }).emit (.kid p e)) =
      { view a with log := (view a).log ++ [.kid p e], tk := upd (view a).tk e true } := by
    simp only [view, St.setE, St.emit, View.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext x; cases x <;> simp only [St.ctlOf, fset]; split <;> simp_all
    all_goals (funext x; simp only [upd, fset]; split <;> simp_all)
  have hi' := inv_kid ha.inv p e (Nat.lt_of_lt_of_le he ha.ne) hc
  exact ⟨ha.trans ⟨Nat.le_refl _, Nat.le_refl _, ⟨_, rfl⟩, hv ▸ hi'⟩, hs⟩

theorem markDead_step (e : Nat) (st : St V) (he : e < st.ne) : Step st (markDead e st) := by
  refine step_ev (v := { view st with log := (view st).log ++ [.dead e], dd := upd (view st).dd e true, td := upd (view st).td e false }) ?_ rfl rfl rfl rfl (fun hi => inv_dead hi e he)
  simp only [view, markDead, St.setE, St.emit, View.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x; cases x <;> simp only [St.ctlOf, fset]; split <;> simp_all
  all_goals (funext x; simp only [upd, fset]; split <;> simp_all)

theorem catchB_step (b : Nat) (x : Err V) (st : St V) : Step st (catchB b x st) := by
  refine .trans (b := { st with tasks := st.tasks ++ [(b, x)] }) (step_view rfl) ?_
  exact (emit_after (step_setE _ _ _ rfl rfl rfl rfl) rfl)

theorem view_pause (x : Nat) (b : Bool) (st : St V) : view (pause x b st) = view st := by
  simp only [view, pause, View.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext y; cases y <;> simp only [St.ctlOf]; split <;> rfl
  all_goals (funext y; split <;> rfl)

/-! ### The operations -/

/-- The function of reaction [[ActiveReaction]] is running, and it is the innermost run. -/
def Here (c : Ctx) (st : St V) : Prop := ∀ x, c.ar = some x → ∃ i S, shape st = (i, x, false) :: S

/-- The condition under which an operation is performed. -/
def Pre : Task V → St V → Prop
  | .exec c _, st => Here c st
  | .evalD _ d, st => d < st.nd
  | _, _ => True

theorem here_step {c : Ctx} {a b : St V} (h : Here c a) (hs : shape b = shape a) : Here c b := by
  intro x hx; rw [hs]; exact h x hx

theorem here_none {c : Ctx} (st : St V) (h : c.ar = none) : Here c st := by
  intro x hx; rw [h] at hx; cases hx

section
variable {rec : Task V → St V → Res V} (hr : ∀ t st, Pre t st → Step st (rec t st).1)
include hr

theorem nestedB_step (st : St V) : Step st (nestedB rec st).1 := by
  unfold nestedB; split
  · exact step_view rfl
  · split
    · exact step_view rfl
    dsimp only
    refine .trans (b := { st with batch := fun i => (st.batch i).orElse fun _ => st.view i }) (step_view rfl) (.trans (hr .flush _ trivial) ?_)
    exact step_view rfl

theorem execB_step (c : Ctx) (p : Prog V) (st : St V) (h : Here c st) : Step st (execB cf rec c p st).1 := by
  have go : ∀ {b : St V} (q : Prog V), Step st b → Step st (rec (.exec c q) b).1 := by
    intro b q hb hi
    exact (hb.trans (hr (.exec c q) b (here_step h (hb hi).2))) hi
  cases p with
  | ret v => exact .refl _
  | retTd p => exact .refl _
  | throw x => exact .refl _
  | read u s k => exact go _ (hr _ _ trivial)
  | write u i v k =>
    simp only [execB]; split
    · exact go _ (.refl _)
    · exact go _ (assignSrc_step _ _ _ _ _)
  | mkSrc v k => exact go _ (newSrc_step _ _ _)
  | mkDer fn k => exact go _ (newDer_step _ _ _ _)
  | mkEff kind fn hd k => exact go _ (hr _ _ trivial)
  | stop e k =>
    simp only [execB]; split
    · exact go _ (hr _ _ trivial)
    · exact go _ (.refl _)
  | signal k =>
    simp only [execB]; split
    · rename_i x F rest hx hF
      obtain ⟨i, S, hs⟩ := h x hx
      simp only [shape, hF, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hs
      exact go _ (getSig_step F rest st hF hs.1.2.2)
    · exact go _ (.refl _)
  | listen s p next => exact go _ (addListener_step _ _ _)
  | aborted s k => exact go _ (.refl _)
  | say v next => exact go _ (step_emit _ _ rfl)
  | flushSync k => exact go _ (nestedB_step hr st)

theorem getB_step (c : Ctx) (u : Bool) (s : Sig) (st : St V) : Step st (getB cf rec c u s st).1 := by
  cases s with
  | src i =>
    simp only [getB]; split
    · exact (track_step _ _).trans (stampS_step _ _)
    · exact .refl _
  | der d =>
    simp only [getB]; split
    · refine step_then (after hr ?_ (by exact trivial)) fun _ _ _ => step_then ?_ fun _ _ _ => ?_
      · refine .trans (b := if tracks c u (.der d) st then track (.der d) (st.emit (.get d)) else st.emit (.get d)) ?_ ?_
        · exact (step_emit st (.get d) rfl).trans (step_ite (fun _ => track_step _ _) (fun _ => .refl _))
        · exact step_ite (fun _ => connect_step _ _) (fun _ => .refl _)
      · exact step_ite1 (fun _ => hr _ _ (by exact trivial)) (fun _ => .refl _)
      · exact step_ite (fun _ => stampS_step _ _) (fun _ => .refl _)
    · exact .refl _

theorem updateB_step (c : Ctx) (d : Nat) (st : St V) : Step st (updateB rec c d st).1 := by
  unfold updateB; split
  · exact .refl _
  · rename_i hd
    split
    · exact .refl _
    · split
      · exact hr _ _ (by exact Nat.lt_of_not_le hd)
      · refine step_then ((after hr (step_emit _ _ rfl) (by exact trivial))) fun o _ hok => ?_
        have : d < (rec (.check c (st.ders d).deps) (st.emit (.check d))).1.nd := Nat.lt_of_lt_of_le (Nat.lt_of_not_le hd) hok.nd
        split
        · exact hr _ _ this
        · exact (emit_after (step_setD _ _ _ rfl) rfl)

theorem handled_ok (c : Ctx) (owner : Option Nat) (r : Res V) {i : Nat} {x : Rx} {b : Bool} {S : List (Nat × Rx × Bool)}
    (hi : Inv (view r.1)) (hs : shape r.1 = (i, x, b) :: S) :
    Ok r.1 (handled rec c owner r).1 ∧ shape (handled rec c owner r).1 = (i, x, true) :: S := by
  obtain ⟨h1, h2⟩ := finish_ok hi hs
  unfold handled; split
  · exact ⟨h1, h2⟩
  · rename_i x _
    obtain ⟨h3, h4⟩ := hr (.handle c x owner) (finish r.1) trivial h1.inv
    exact ⟨h1.trans h3, h4.trans h2⟩

theorem settleD_step (c : Ctx) (d : Nat) (F : Run) (st : St V) : Step st (settleD rec c d F st).1 := by
  unfold settleD; split
  · exact (after hr (.trans (b := commitD d F st) (step_setD _ _ _ rfl) (addReacts_step _ _ _)) (by exact trivial))
  · exact step_setD _ _ _ rfl

theorem settleE_step (c : Ctx) (e : Nat) (F : Run) (st : St V) : Step st (settleE rec c e F st).1 := by
  unfold settleE; split
  · exact .refl _
  · exact (after hr (.trans (b := outdated F (commitE e F st)) (.trans (b := commitE e F st) (step_setE _ _ _ rfl rfl rfl rfl) (step_view rfl)) (addReacts_step _ _ _)) (by exact trivial))

theorem evalTail_ok (c : Ctx) (d : Nat) (owner : Option Nat) (fn : Prog V) (st : St V) {i : Nat} {S : List (Nat × Rx × Bool)}
    (hi : Inv (view st)) (hs : shape st = (i, .der d, false) :: S) :
    Ok st (evalTail cf rec c d owner fn st).1 ∧ shape (evalTail cf rec c d owner fn st).1 = S := by
  have hh : Here (ctxD c owner d) st := by
    intro x hx
    simp only [Pkg07Reactivity05.ctxD, Option.some.injEq] at hx
    exact ⟨i, S, hx ▸ hs⟩
  obtain ⟨h1, h2⟩ := hr (.exec (ctxD c owner d) fn) st hh hi
  unfold evalTail
  generalize rec (.exec (ctxD c owner d) fn) st = q at h1 h2
  rw [hs] at h2
  dsimp only
  split
  · rename_i hq; simp [shape, hq] at h2
  · rename_i F _ _
    obtain ⟨h3, h4⟩ := handled_ok hr c owner q h1.inv h2
    obtain ⟨h5, h6⟩ := settleD_step hr c d F (handled rec c owner q).1 h3.inv
    obtain ⟨h7, h8⟩ := staleLate_step d F (settleD rec c d F (handled rec c owner q).1).1 h5.inv
    obtain ⟨h9, h10, -⟩ := endRun_ok h7.inv ((h8.trans h6).trans h4)
    have hok := (((h1.trans h3).trans h5).trans h7).trans h9
    generalize endRun (staleLate d F (settleD rec c d F (handled rec c owner q).1).1) = y at hok h10
    have h11 : Step y _ := step_then (r := ((rec (.fire c.td (endLs (staleLate d F (settleD rec c d F (handled rec c owner q).1).1))) y).1, (settleD rec c d F (handled rec c owner q).1).2))
      (f := fun _ st => (storeD cf d (derVal cf q.2 (handled rec c owner q).2) st, unitOf (handled rec c owner q).2)) (hr _ y trivial) (fun _ _ _ => storeD_step _ _ _)
    obtain ⟨h12, h13⟩ := h11 hok.inv
    exact ⟨hok.trans h12, h13.trans h10⟩

theorem evalB_step (c : Ctx) (d : Nat) (st : St V) (hd : d < st.nd) : Step st (evalB cf rec c d st).1 := by
  unfold evalB; dsimp only
  split
  · exact (emit_after (step_setD _ _ _ rfl) rfl)
  · split
    · exact .refl _
    · have h0 : Step st (rec (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) { st with busy := d :: st.busy }).1 :=
        (after hr (step_view (b := { st with busy := d :: st.busy }) rfl) (by exact trivial))
      revert h0
      generalize rec (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) { st with busy := d :: st.busy } = q0
      intro h0
      split
      · exact h0.trans (step_view rfl)
      · intro hi
        obtain ⟨h1, h2⟩ := h0 hi
        obtain ⟨h3, h4⟩ := startD_ok d q0.1 h1.inv (Nat.lt_of_lt_of_le hd h1.nd)
        obtain ⟨h5, h6⟩ := hr (.fire c.td (q0.1.lsOf (q0.1.ctlOf (.der d)))) (startD d q0.1) trivial h3.inv
        obtain ⟨h7, h8⟩ := evalTail_ok (cf := cf) hr c d (st.ders d).owner (st.ders d).fn _ h5.inv (h6.trans h4)
        have hok := ((h1.trans h3).trans h5).trans h7
        exact ⟨hok.trans (busy_step _ _ hok.inv).1, h8.trans h2⟩

theorem runTail_ok (c : Ctx) (e : Nat) (kind : EKind) (fn : Prog V) (st : St V) {i : Nat} {S : List (Nat × Rx × Bool)}
    (hi : Inv (view st)) (hs : shape st = (i, .eff e, false) :: S) :
    Ok st (runTail rec c e kind fn st).1 ∧ shape (runTail rec c e kind fn st).1 = S := by
  have hh : Here (ctxE c e kind) st := by
    intro x hx
    simp only [Pkg07Reactivity05.ctxE] at hx
    split at hx
    · cases hx; exact ⟨i, S, hs⟩
    · cases hx
  obtain ⟨h1, h2⟩ := hr (.exec (ctxE c e kind) fn) st hh hi
  unfold runTail
  generalize rec (.exec (ctxE c e kind) fn) st = q at h1 h2
  rw [hs] at h2
  dsimp only
  split
  · rename_i hq; simp [shape, hq] at h2
  · rename_i F _ _
    obtain ⟨h3, h4⟩ := handled_ok hr c (some e) q h1.inv h2
    generalize handled rec c (some e) q = h at h3 h4
    obtain ⟨h5, h6⟩ := settleE_step hr ⟨some e, none, c.td, c.vw⟩ e F h.1 h3.inv
    generalize settleE rec ⟨some e, none, c.td, c.vw⟩ e F h.1 = r at h5 h6
    obtain ⟨h9, h10⟩ := endE_ok (fnOf h.2) q.2.isOk h5.inv (h6.trans h4)
    have hok := ((h1.trans h3).trans h5).trans h9
    generalize storeTd e (fnOf h.2) q.2.isOk (endRun r.1) = y at hok h10
    have h11 : Step y _ := step_then (r := ((rec (.fire c.td (endLs r.1)) y).1, unitOf r.2))
      (f := fun _ st => andThen (st, unitOf h.2) fun _ st => if (st.effs e).dead then rec (.tear c e) st else (st, .ok .unit)) (hr _ y trivial)
      (fun _ _ _ => step_then (.refl _) (fun _ _ _ => by
        dsimp only; split
        · exact hr _ _ trivial
        · exact .refl _))
    obtain ⟨h12, h13⟩ := h11 hok.inv
    exact ⟨hok.trans h12, h13.trans h10⟩

theorem runGo_step (c : Ctx) (e : Nat) (w : Why) (st : St V) : Step st (runGo rec c e w st).1 := by
  unfold runGo; split
  · exact .refl _
  · rename_i hc
    intro hi
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨h1, h2⟩ := startE_ok e w st hi hc.1 hc.2
    obtain ⟨h3, h4⟩ := hr (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) (startE e w st) trivial h1.inv
    obtain ⟨h5, h6⟩ := runTail_ok hr c e (st.effs e).kind (st.effs e).fn _ h3.inv (h4.trans h2)
    exact ⟨(h1.trans h3).trans h5, h6⟩

theorem runB_step (c : Ctx) (e : Nat) (w : Why) (st : St V) : Step st (runB rec c e w st).1 := by
  unfold runB; split
  · exact .refl _
  · refine step_then ?_ fun _ _ _ => step_then (hr _ _ trivial) fun _ _ _ => runGo_step hr c e w _
    exact (after hr ((step_emit _ _ rfl).trans (step_setE _ _ _ rfl rfl rfl rfl)) (by exact trivial))

theorem suspB_step (c : Ctx) (d e : Nat) (st : St V) : Step st (suspB rec c d e st).1 := by
  unfold suspB; dsimp only; split
  · exact .refl _
  · refine step_then ?_ fun _ _ _ => step_then ?_ fun _ _ _ => hr _ _ trivial
    · unfold suspTd; split
      · exact suspE_step _ _
      · rename_i p hp
        exact ((takeTd_step e st (by rw [hp]; rfl)).trans (suspE_step _ _)).trans (hr _ _ (here_none _ rfl))
    · exact (after hr ((after hr ((abortIf_step _ _ _).trans (cutRun_step _ _)) (by exact trivial))) (by exact trivial))

theorem dropB_step (c : Ctx) (rx : Rx) (k : Nat) (st : St V) : Step st (dropB rec c rx k st).1 := by
  unfold dropB; dsimp only
  have h0 : Step st (delReact rx k st) := step_setD _ _ _ rfl
  split
  · refine step_then ?_ fun _ _ _ => hr _ _ trivial
    exact (after hr ((after hr (h0.trans ((staleIf_step _ _).trans ((abortIf_step _ _ _).trans ((cutRun_step _ _).trans (disconnect_step _ _))))) (by exact trivial))) (by exact trivial))
  · exact h0

theorem dirtyB_step (e : Nat) (st : St V) : Step st (dirtyB rec e st).1 := by
  unfold dirtyB; split
  · exact .refl _
  · exact hr _ _ trivial

theorem runDirty_step (e : Nat) (o : Out V) (st : St V) : Step st (runDirty rec e o st).1 := by
  unfold runDirty; split
  · exact hr _ _ trivial
  · exact .refl _

/-- One operation, if the operations that it calls keep the invariant. -/
theorem body_step (t : Task V) (st : St V) (hp : Pre t st) : Step st (body cf rec t st).1 := by
  cases t with
  | exec c p => exact execB_step hr c p st hp
  | fire td ps =>
    cases ps with
    | nil => exact .refl _
    | cons p ps => exact (after hr (hr (.exec (ctxA td) p) st (here_none _ rfl)) (by exact trivial))
  | get c u s => exact getB_step hr c u s st
  | update c d => exact updateB_step hr c d st
  | check c ps =>
    cases ps with
    | nil => exact .refl _
    | cons p ps =>
      simp only [body]; split
      · split
        · exact hr _ _ trivial
        · exact .refl _
      · refine step_then (hr _ _ trivial) fun _ _ _ => ?_
        split
        · exact hr _ _ trivial
        · exact .refl _
  | evalD c d => exact evalB_step hr c d st hp
  | destroyOwned c d =>
    simp only [body]; split
    · exact .refl _
    · exact step_then (hr _ _ trivial) fun _ _ _ => (after hr (step_setD _ _ _ rfl) (by exact trivial))
  | runE c e w => exact runB_step hr c e w st
  | mk c kind fn h =>
    simp only [body]; split
    · exact .refl _
    · have h0 := (newEff_step kind fn h c.ae st).trans (addOwned_step c.ar kind st.ne _)
      split
      · exact h0.trans (attach_step _ _ _)
      · have h1 := h0.trans (hr (.runE c st.ne .first) _ trivial)
        split
        · exact h1.trans (attach_step _ _ _)
        · exact h1.trans (step_then (hr _ _ trivial) fun _ _ _ => .refl _)
  | destroy c e =>
    simp only [body]; split
    · exact .refl _
    · rename_i hd
      intro hi
      have he : e < st.ne := by
        have := hi.ex e
        simp only [view] at this
        grind
      refine step_then ?_ (fun _ _ h1 => step_then ?_ fun _ _ h2 => step_then (hr _ _ trivial) fun _ _ h3 => ?_) hi
      · exact (after hr (beginDestroy_step _ _) (by exact trivial))
      · exact (after hr (step_setE _ _ _ rfl rfl rfl rfl) (by exact trivial))
      · exact markDead_step _ _ (Nat.lt_of_lt_of_le he (Nat.le_trans h1.ne (Nat.le_trans h2.ne h3.ne)))
  | destroyL c p es =>
    cases es with
    | nil => exact .refl _
    | cons e es =>
      simp only [body]; split
      · exact hr _ _ trivial
      · rename_i hd
        intro hi
        have he : e < st.ne := by
          have := hi.ex e
          simp only [view] at this
          grind
        split
        · exact (((abortIf_step (.eff e) (.kid p e) st).trans (.trans (b := detach e (abortIf (.eff e) (.kid p e) st)) (step_setE _ _ _ rfl rfl rfl rfl)
            (hr _ _ (by exact trivial)))).trans (hr _ _ (by exact trivial))) hi
        · exact step_then ((after hr ((after hr (takeKid_step p e st he) (by exact trivial))) (by exact trivial))) (fun _ _ _ => hr _ _ trivial) hi
  | tear c e =>
    simp only [body]; split
    · exact .refl _
    · rename_i p hp
      have h0 := (takeTd_step e st (by rw [hp]; rfl)).trans (hr (.exec (ctxT c) p) _ (here_none _ rfl))
      split
      · exact h0
      · exact (after hr h0 (by exact trivial))
  | drop c rx ss =>
    cases ss with
    | nil => exact .refl _
    | cons s ss =>
      cases s with
      | src i => exact hr _ _ trivial
      | der k => exact step_then (dropB_step hr c rx k st) fun _ _ _ => hr _ _ trivial
  | suspend c d es =>
    cases es with
    | nil => exact .refl _
    | cons e es => exact step_then (suspB_step hr c d e st) fun _ _ _ => hr _ _ trivial
  | resume c d es =>
    cases es with
    | nil => exact .refl _
    | cons e es =>
      simp only [body]; split
      · exact step_then (hr _ _ trivial) fun _ _ _ => hr _ _ trivial
      · exact hr _ _ trivial
  | reconn c d =>
    exact step_then ((after hr (step_emit _ _ rfl) (by exact trivial))) fun _ _ _ => (after hr (connect_step _ _) (by exact trivial))
  | relink c d ps =>
    cases ps with
    | nil => exact .refl _
    | cons p ps =>
      simp only [body]
      refine (addReact_step (.der d) p.sig st).trans ?_
      split
      · exact hr _ _ trivial
      · split
        · exact hr _ _ trivial
        · exact step_then (hr _ _ trivial) fun _ _ _ => hr _ _ trivial
  | handle c x e =>
    cases e with
    | none => exact .refl _
    | some e =>
      simp only [body]; split
      · exact .refl _
      · exact hr _ _ trivial
  | invoke c x e =>
    cases e with
    | none => exact .refl _
    | some e =>
      simp only [body]; split
      · exact .refl _
      · split
        · exact .refl _
        · split
          · exact .refl _
          · exact step_then ((after hr (catchB_step _ _ _) (by exact trivial))) fun _ _ _ => .refl _
  | trav es =>
    cases es with
    | nil => exact .refl _
    | cons e es =>
      simp only [body]; split
      · exact hr _ _ trivial
      · have h0 : Step st (reach e st) := step_view rfl
        split
        · exact h0.trans (step_then (dirtyB_step hr _ _) fun _ _ _ => step_then (runDirty_step hr _ _ _) fun _ _ _ => hr _ _ trivial)
        · exact (after hr h0 (by exact trivial))
  | users es =>
    cases es with
    | nil => exact .refl _
    | cons e es =>
      simp only [body]; split
      · exact hr _ _ trivial
      · split
        · exact step_then (hr _ _ trivial) fun _ _ _ => hr _ _ trivial
        · exact step_then (dirtyB_step hr _ _) fun _ _ _ => step_then (runDirty_step hr _ _ _) fun _ _ _ => hr _ _ trivial
  | handlers bs =>
    cases bs with
    | nil => exact .refl _
    | cons b bs =>
      obtain ⟨b, x⟩ := b
      exact step_then (hr _ _ (here_none _ rfl)) fun _ _ _ => hr _ _ trivial
  | round =>
    exact step_then ((after hr (step_view (b := beginRound st) rfl) (by exact trivial))) fun _ _ _ => (after hr (step_view rfl) (by exact trivial))
  | flush =>
    simp only [body]
    refine step_then ((after hr (step_view (b := { st with tasks := [] }) rfl) (by exact trivial))) fun _ _ _ => step_then (hr _ _ trivial) fun _ _ _ => ?_
    split
    · exact .refl _
    · exact hr _ _ trivial

end

/-- Every operation, with any amount of host resources, keeps the invariant, extends the log, and ends the runs that it
  starts. -/
theorem go_step (n : Nat) (t : Task V) (st : St V) (hp : Pre t st) : Step st (go cf n t st).1 := by
  induction n generalizing t st with
  | zero => exact .refl _
  | succ n ih => exact body_step ih t st hp

/-- An operation of a history. -/
theorem step_ok (n : Nat) (o : Op V) (st : St V) : Step st (step cf n o st) := by
  cases o with
  | handler p => exact (emit_after (go_step n _ st (here_none _ rfl)) rfl)
  | flush => exact (emit_after ((go_step n .flush st trivial).trans (step_view (b := endFlush _) rfl)) rfl)
  | pause e b => exact step_view (view_pause e b st)

/-- The operations of a history. -/
theorem steps_ok (n : Nat) (ops : List (Op V)) (st : St V) : Step st (steps cf n ops st) := by
  induction ops generalizing st with
  | nil => exact .refl _
  | cons o ops ih => exact (step_ok n o st).trans (ih _)

end SvelteReactivity.Pkg07Reactivity12
