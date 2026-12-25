/-
  Annex D.1, package 07-reactivity-05: what every operation does. `go_did`: it performs a sequence of primitive changes
  (`Steps`), so it keeps the invariant, and every signal that it aborts has a cause among the events of the same
  operation (`Caus`), which the requirements on abort signals are about (reactivity.abort.derived-owned).

  Clause references: those of `Pkg07Reactivity05Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity05Micro

namespace SvelteReactivity.Pkg07Reactivity05

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {fl : Bool}

/-! ### New events -/

/-- The log of `b` continues that of `a`. -/
def Ext (a b : St V) : Prop := ∃ suf, b.log = a.log ++ suf

/-- Event `ev` happened between `a` and `b`. -/
def New (a b : St V) (ev : Ev V) : Prop := ∃ suf, b.log = a.log ++ suf ∧ ev ∈ suf

theorem Ext.refl (a : St V) : Ext a a := ⟨[], by simp⟩
theorem Ext.trans {a b c : St V} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2; exact ⟨x ++ y, by rw [hy, hx, List.append_assoc]⟩
theorem Ext.of_eq {a b : St V} (h : b.log = a.log) : Ext a b := ⟨[], by simp [h]⟩
theorem Ext.one {a b : St V} {ev : Ev V} (h : b.log = a.log ++ [ev]) : Ext a b := ⟨_, h⟩
theorem Ext.mem {a b : St V} (h : Ext a b) {ev : Ev V} (hm : ev ∈ a.log) : ev ∈ b.log := by
  obtain ⟨x, hx⟩ := h; rw [hx]; exact List.mem_append_left _ hm

theorem New.right {a b c : St V} {ev : Ev V} (h : New a b ev) (h2 : Ext b c) : New a c ev := by
  obtain ⟨x, hx, hm⟩ := h; obtain ⟨y, hy⟩ := h2
  exact ⟨x ++ y, by rw [hy, hx, List.append_assoc], List.mem_append_left _ hm⟩
theorem New.left {a b c : St V} {ev : Ev V} (h : New b c ev) (h2 : Ext a b) : New a c ev := by
  obtain ⟨x, hx, hm⟩ := h; obtain ⟨y, hy⟩ := h2
  exact ⟨y ++ x, by rw [hx, hy, List.append_assoc], List.mem_append_right _ hm⟩
theorem New.split {a b c : St V} {ev : Ev V} (h : New a c ev) (h1 : Ext a b) (h2 : Ext b c) : New a b ev ∨ New b c ev := by
  obtain ⟨z, hz, hm⟩ := h; obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  have : z = x ++ y := by
    have : a.log ++ z = a.log ++ (x ++ y) := by rw [← hz, hy, hx, List.append_assoc]
    exact List.append_cancel_left this
  subst this
  rcases List.mem_append.mp hm with hm | hm
  · exact .inl ⟨x, hx, hm⟩
  · exact .inr ⟨y, hy, hm⟩
theorem New.one {a b : St V} {ev : Ev V} (h : b.log = a.log ++ [ev]) : New a b ev := ⟨[ev], h, by simp⟩
theorem New.eq {a b : St V} {ev x : Ev V} (h : b.log = a.log ++ [ev]) (hn : New a b x) : x = ev := by
  obtain ⟨z, hz, hm⟩ := hn
  have := List.append_cancel_left (hz.symm.trans h); subst this; simpa using hm
theorem New.no {a b : St V} {x : Ev V} (h : b.log = a.log) (hn : New a b x) : False := by
  obtain ⟨z, hz, hm⟩ := hn
  have : z = [] := by have := hz.symm.trans h; simpa using this
  subst this; cases hm
theorem New.log {a b : St V} {ev : Ev V} (h : New a b ev) : ev ∈ b.log := by
  obtain ⟨z, hz, hm⟩ := h; rw [hz]; exact List.mem_append_right _ hm

@[simp] theorem emit_log (st : St V) (ev : Ev V) : (st.emit ev).log = st.log ++ [ev] := rfl

theorem setVal_log (d : Nat) (r : Except (Err V) V) (st : St V) : (setVal cf d r st).log = st.log := by
  unfold setVal; dsimp only; split <;> rfl

theorem abortCtl_log (x : Rx) (s : Nat) (w : AWhy) (st : St V) : (abortCtl x s w st).log = st.log ++ [.abort s w] := by
  unfold abortCtl; cases x <;> rfl

/-- A primitive change records at most one event, and an abort is one of two changes. -/
theorem mic_log {a b : St V} (m : Mic cf fl a b) : b.log = a.log ∨ ∃ ev, b.log = a.log ++ [ev] := by
  cases m with
  | ben h => exact .inl h.log
  | flow _ h => exact .inl h.log
  | emit ev _ => exact .inr ⟨ev, rfl⟩
  | setSrc => exact .inr ⟨_, rfl⟩
  | newEff => exact .inl rfl
  | pushD => exact .inr ⟨_, rfl⟩
  | callD d h => obtain ⟨F, rest, hr, _⟩ := h; unfold callD; rw [hr]; exact .inr ⟨_, rfl⟩
  | pushE => exact .inr ⟨_, rfl⟩
  | getSig F rest => unfold getSig; split <;> exact .inr ⟨_, rfl⟩
  | finish h => obtain ⟨F, rest, hr, _⟩ := h; unfold finish; rw [hr]; exact .inr ⟨_, rfl⟩
  | popRun => exact .inl rfl
  | popD d h => obtain ⟨F, rest, hr, _⟩ := h; unfold popD; rw [hr]; exact .inl rfl
  | popE e td r h => obtain ⟨F, rest, hr, _⟩ := h; unfold popE; rw [hr]; exact .inl rfl
  | commitE => exact .inl rfl
  | abortCtl x s w => exact .inr ⟨_, abortCtl_log _ _ _ _⟩
  | abortTop => exact .inr ⟨_, rfl⟩
  | storeD => exact .inr ⟨_, by unfold storeD; rw [emit_log, setVal_log]⟩
  | inertD => exact .inr ⟨_, rfl⟩
  | setClean => exact .inr ⟨_, rfl⟩
  | setStale => exact .inl rfl
  | disc => exact .inr ⟨_, rfl⟩
  | untd => exact .inl rfl
  | susp => exact .inl rfl
  | clearDeps => exact .inl rfl
  | kill => exact .inl rfl

theorem Steps.ext {a b : St V} (h : Steps cf fl a b) : Ext a b := by
  induction h with
  | refl => exact .refl _
  | snoc _ m ih =>
    refine ih.trans ?_
    rcases mic_log m with h | ⟨ev, h⟩
    · exact .of_eq h
    · exact .one h

/-! ### Causes of aborts -/

/-- What happened between `a` and `b` that made the abort of signal `s` for the reason `w` necessary:
  * `rerun`: RunEffect or ExecuteDerived was performed on the reaction that requested the signal;
  * `disc d`, `susp d e`: `d` was disconnected;
  * `kid p e`: DestroyEffectChildren was performed on `p`, because `p` was destroyed, ran again, was suspended, or is a
    boundary that handled an exception;
  * `late e`, `cut d`: the reaction ran.
  The destruction of an effect as one that a derived owns (step 5 of sec-executederived) is not among them. -/
def Cause (a b : St V) (s : Nat) : AWhy → Prop
  | .rerun => (∃ e w r, New a b (.rerun e w) ∧ Ev.sig r (.eff e) s ∈ b.log) ∨ (∃ d r r', New a b (.renew d r) ∧ Ev.sig r' (.der d) s ∈ b.log)
  | .disc d => New a b (.disc d)
  | .susp d _ => New a b (.disc d)
  | .kid p _ => New a b (.destroying p) ∨ (∃ w, New a b (.rerun p w)) ∨ New a b (.susp p) ∨ ∃ x, New a b (.caught p x)
  | .late e => ∃ r w, New a b (.start e r w)
  | .cut d => ∃ r, New a b (.renew d r)

/-- Every abort between `a` and `b` has a cause there, except those that `ex` allows. -/
def Caus (ex : Nat → AWhy → Prop) (a b : St V) : Prop := ∀ s w, New a b (.abort s w) → ex s w ∨ Cause a b s w

theorem Cause.right {a b c : St V} {s : Nat} {w : AWhy} (h : Cause a b s w) (h2 : Ext b c) : Cause a c s w := by
  cases w with
  | rerun => exact h.imp (fun ⟨e, w, r, h, g⟩ => ⟨e, w, r, h.right h2, h2.mem g⟩) (fun ⟨d, r, r', h, g⟩ => ⟨d, r, r', h.right h2, h2.mem g⟩)
  | disc d => exact New.right h h2
  | susp d e => exact New.right h h2
  | kid p e => exact h.imp (·.right h2) (Or.imp (fun ⟨w, h⟩ => ⟨w, h.right h2⟩) (Or.imp (·.right h2) (fun ⟨x, h⟩ => ⟨x, h.right h2⟩)))
  | late e => exact h.imp fun _ h => h.imp fun _ h => h.right h2
  | cut d => exact h.imp fun _ h => h.right h2

theorem Cause.left {a b c : St V} {s : Nat} {w : AWhy} (h : Cause b c s w) (h2 : Ext a b) : Cause a c s w := by
  cases w with
  | rerun => exact h.imp (fun ⟨e, w, r, h, g⟩ => ⟨e, w, r, h.left h2, g⟩) (fun ⟨d, r, r', h, g⟩ => ⟨d, r, r', h.left h2, g⟩)
  | disc d => exact New.left h h2
  | susp d e => exact New.left h h2
  | kid p e => exact h.imp (·.left h2) (Or.imp (fun ⟨w, h⟩ => ⟨w, h.left h2⟩) (Or.imp (·.left h2) (fun ⟨x, h⟩ => ⟨x, h.left h2⟩)))
  | late e => exact h.imp fun _ h => h.imp fun _ h => h.left h2
  | cut d => exact h.imp fun _ h => h.left h2

/-- No exception. -/
def nex : Nat → AWhy → Prop := fun _ _ => False

/-- What an operation does: primitive changes, and aborts with causes. -/
structure Did (cf : Cfg V) (fl : Bool) (ex : Nat → AWhy → Prop) (a b : St V) : Prop where
  steps : Steps cf fl a b
  caus : Caus ex a b

variable {ex : Nat → AWhy → Prop}

theorem Did.refl (a : St V) : Did cf fl ex a a := ⟨.refl, fun _ _ h => absurd h (fun h => New.no rfl h)⟩

theorem Did.trans {a b c : St V} (h1 : Did cf fl ex a b) (h2 : Did cf fl ex b c) : Did cf fl ex a c :=
  ⟨h1.steps.trans h2.steps, fun s w h => by
    rcases h.split h1.steps.ext h2.steps.ext with h | h
    · exact (h1.caus s w h).imp id (·.right h2.steps.ext)
    · exact (h2.caus s w h).imp id (·.left h1.steps.ext)⟩

theorem Did.up {a b : St V} (h : Did cf false ex a b) : Did cf fl ex a b := ⟨h.steps.up, h.caus⟩

theorem Did.weak {a b : St V} (h : Did cf fl nex a b) : Did cf fl ex a b := ⟨h.steps, fun s w g => (h.caus s w g).imp False.elim id⟩

/-- The exceptions have causes that happened before or after. -/
theorem Did.absorb {ex' : Nat → AWhy → Prop} {a b : St V} (h : Did cf fl ex' a b)
    (g : ∀ s w, ex' s w → ex s w ∨ Cause a b s w) : Did cf fl ex a b :=
  ⟨h.steps, fun s w n => (h.caus s w n).elim (g s w) .inr⟩

/-- The exceptions of the last part have causes that happened before or in it. -/
theorem Did.next {ex' : Nat → AWhy → Prop} {a b c : St V} (h1 : Did cf fl ex a b) (h2 : Did cf fl ex' b c)
    (g : ∀ s w, ex' s w → ex s w ∨ Cause a c s w) : Did cf fl ex a c :=
  ⟨h1.steps.trans h2.steps, fun s w h => by
    rcases h.split h1.steps.ext h2.steps.ext with h | h
    · exact (h1.caus s w h).imp id (·.right h2.steps.ext)
    · exact (h2.caus s w h).elim (g s w) (fun h => .inr (h.left h1.steps.ext))⟩

/-- `Did`, and event `ev` happened. -/
structure DidE (cf : Cfg V) (fl : Bool) (ev : Ev V) (a b : St V) : Prop where
  did : Did cf fl nex a b
  new : New a b ev

theorem DidE.trans {ev : Ev V} {a b c : St V} (h1 : DidE cf fl ev a b) (h2 : Did cf fl nex b c) : DidE cf fl ev a c :=
  ⟨h1.did.trans h2, h1.new.right h2.steps.ext⟩

theorem DidE.next {ev : Ev V} {ex' : Nat → AWhy → Prop} {a b c : St V} (h1 : DidE cf fl ev a b) (h2 : Did cf fl ex' b c)
    (g : ∀ s w, ex' s w → New a c ev → Ext b c → Cause a c s w) : DidE cf fl ev a c :=
  have n := h1.new.right h2.steps.ext
  ⟨h1.did.next h2 (fun s w h => .inr (g s w h n h2.steps.ext)), n⟩

/-- A primitive change that does not abort. -/
theorem Did.mic {a b : St V} (m : Mic cf fl a b) (h : ∀ s w, b.log ≠ a.log ++ [.abort s w]) : Did cf fl ex a b :=
  ⟨m.one, fun s w n => by
    rcases mic_log m with g | ⟨ev, g⟩
    · exact (New.no g n).elim
    · have := New.eq g n; subst this; exact absurd g (h s w)⟩

theorem Did.ben {a b : St V} (h : Ben a b) : Did cf fl ex a b := .mic (.ben h) (fun s w g => by
  rw [h.log] at g; have := congrArg List.length g; simp at this)

theorem Did.emit (st : St V) (ev : Ev V) (h : plain ev = true) : Did cf fl ex st (st.emit ev) :=
  .mic (.emit ev h) (fun s w g => by rw [emit_log] at g; have := List.append_cancel_left g; cases this; cases h)

theorem log_ne {l l' : List (Ev V)} {ev : Ev V} {s : Nat} {w : AWhy} (h : l' = l ++ [ev]) (hn : ev ≠ .abort s w) : l' ≠ l ++ [.abort s w] := by
  intro g; rw [h] at g; have := List.append_cancel_left g; simp at this; exact hn this
theorem log_ne' {l l' : List (Ev V)} {ev : Ev V} (h : l' = l) : l' ≠ l ++ [ev] := by
  intro g; rw [h] at g; have := congrArg List.length g; simp at this

/-! ### Benign changes -/

theorem Ben.refl (a : St V) : Ben a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ => .refl _, fun _ _ _ h => .inl h⟩

theorem EKeep.trans {a b c : ER V} (h : EKeep a b) (g : EKeep b c) : EKeep a c :=
  ⟨g.1.trans h.1, g.2.trans h.2, g.3.trans h.3, g.4.trans h.4, g.5.trans h.5, g.6.trans h.6, g.7.trans h.7, g.8.trans h.8, fun x => g.9 (h.9 x)⟩

theorem Ben.trans {a b c : St V} (h : Ben a b) (g : Ben b c) : Ben a c :=
  ⟨g.log.trans h.log, g.ks.trans h.ks, g.nr.trans h.nr, g.nc.trans h.nc, g.cut.trans h.cut, g.wv.trans h.wv, g.sver.trans h.sver,
   g.coll.trans h.coll, g.seen.trans h.seen, g.ne.trans h.ne, Nat.le_trans h.nd g.nd, fun s => (g.ab s).trans (h.ab s),
   fun d => (g.ctl d).trans (h.ctl d), fun d => (g.stale d).trans (h.stale d), fun d => (g.redo d).trans (h.redo d), fun d x => h.clean d (g.clean d x),
   fun e => (h.eff e).trans (g.eff e), fun d e hd he => by
    rcases h.owned d e hd he with x | x
    · exact g.owned d e (Nat.lt_of_lt_of_le hd h.nd) x
    · exact .inr ((g.eff e).dead.trans x)⟩

theorem Ben.setE (st : St V) (e : Nat) (r : ER V) (h : EKeep (st.effs e) r) : Ben st (st.setE e r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun x => by
    by_cases hx : x = e
    · subst hx; simpa [St.setE] using h
    · simp only [St.setE, fset_ne _ _ hx]; exact .refl _, fun _ _ _ h => .inl h⟩

theorem Ben.setD (st : St V) (d : Nat) (r : DR V) (h1 : r.ctl = (st.ders d).ctl) (h2 : r.stale = (st.ders d).stale)
    (h3 : r.clean = true → (st.ders d).clean = true)
    (h4 : ∀ e, e ∈ (st.ders d).owned → e ∈ r.owned ∨ (st.effs e).dead = true := by exact fun _ h => .inl h)
    (h5 : r.redo = (st.ders d).redo := by rfl) : Ben st (st.setD d r) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun _ => .refl _, fun x e _ he => ?_⟩
  rotate_left 4
  · by_cases hx : x = d
    · subst hx; simpa [St.setD] using h4 e he
    · simp only [St.setD, fset_ne _ _ hx]; exact .inl he
  all_goals
    by_cases hx : x = d
    · subst hx; simpa [St.setD] using (by assumption)
    · simp [St.setD, fset_ne _ _ hx]

theorem Ben.runs {st : St V} (rs : List Run) (h : rs.map Run.key = st.runs.map Run.key) : Ben st { st with runs := rs } :=
  ⟨rfl, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ => .refl _, fun _ _ _ h => .inl h⟩

theorem Ben.top (st : St V) (f : Run → Run) (h : ∀ F, (f F).key = F.key) : Ben st (st.top f) :=
  .runs _ (by cases st.runs with | nil => rfl | cons F r => simp [onTop, h])

theorem Ben.track (s : Sig) (st : St V) : Ben st (track s st) := .top _ _ (fun _ => rfl)
theorem Ben.stamp (s : Sig) (st : St V) : Ben st (stampS s st) := .top _ _ (fun _ => rfl)
theorem Ben.own (tr : Bool) (s : Sig) (st : St V) : Ben st (ownS tr s st) := by
  unfold ownS; split
  · exact .top _ _ (fun _ => rfl)
  · exact .refl _

theorem Ben.newSrc (tr : Bool) (v : V) (st : St V) : Ben st (newSrc tr v st) :=
  Ben.trans (b := { st with sval := fset st.sval st.ns v, ns := st.ns + 1 })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ => .refl _, fun _ _ _ h => .inl h⟩ (.own _ _ _)

theorem Ben.newDer {st : St V} (h : InvE st) (tr : Bool) (fn : Prog V) (ae : Option Nat) : Ben st (newDer tr fn ae st) := by
  refine Ben.trans (b := { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 }) ?_ (.own _ _ _)
  obtain ⟨h1, h2, h3⟩ := h.freshD st.nd (Nat.le_refl _)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, fun _ => rfl, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun _ => .refl _, fun x e hd he => ?_⟩
  rotate_left 4
  · dsimp only; rw [fset_ne _ _ (by omega)]; exact .inl he
  all_goals
    by_cases hx : x = st.nd
    · subst hx; simp [h1, h2, h3]
    · simp [fset_ne _ _ hx]

theorem Ben.attach (p : Option Nat) (e : Nat) (st : St V) : Ben st (attach p e st) := by
  unfold Pkg07Reactivity05.attach; split
  · exact .setE _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · exact .refl _
theorem Ben.addOwned (ar : Option Rx) (k : EKind) (e : Nat) (st : St V) : Ben st (addOwned ar k e st) := by
  unfold Pkg07Reactivity05.addOwned; split
  · split
    · exact .refl _
    · exact .setD _ _ _ rfl rfl id (fun _ h => .inl (List.mem_append_left _ h))
  · exact .refl _
theorem Ben.addListener (s : Nat) (p : Prog V) (st : St V) : Ben st (addListener s p st) := by
  unfold Pkg07Reactivity05.addListener; split
  · exact .refl _
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun x => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ => .refl _, fun _ _ _ h => .inl h⟩
    by_cases hx : x = s
    · subst hx; simp
    · simp [fset_ne _ _ hx]
theorem Ben.addReact (rx : Rx) (s : Sig) (st : St V) : Ben st (addReact rx s st) := by
  unfold Pkg07Reactivity05.addReact; split
  · exact .refl _
  · split
    · exact .refl _
    · exact .setD _ _ _ rfl rfl id
theorem Ben.addReacts (rx : Rx) (ss : List Sig) : ∀ (st : St V), Ben st (addReacts rx ss st) := by
  unfold Pkg07Reactivity05.addReacts
  induction ss with
  | nil => exact fun st => .refl st
  | cons s ss ih => intro st; rw [List.foldl_cons]; exact (Ben.addReact _ _ _).trans (ih _)
theorem Ben.commitD (d : Nat) (F : Run) (st : St V) : Ben st (commitD d F st) := .setD _ _ _ rfl rfl id
theorem Ben.views {st : St V} (v b : Nat → Option V) (t : List (Nat × Err V)) : Ben st { st with view := v, batch := b, tasks := t } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ => .refl _, fun _ _ _ h => .inl h⟩

/-! ### What each operation does -/

/-- The exceptions of an operation: DestroyEffectChildren and SuspendOwnedEffects do not know why they are performed. -/
def exOf : Task V → Nat → AWhy → Prop
  | .destroyL _ p _, _, w => ∃ e, w = .kid p e
  | .suspend _ d _, _, w => ∃ e, w = .susp d e
  | _, _, _ => False

/-- Whether an operation is one of a flush. -/
def isFlow : Task V → Bool
  | .trav _ | .users _ | .handlers _ | .round | .flush => true
  | _ => false

/-- When an active reaction is given, its run is the innermost one, and its function is running. -/
def Active (c : Ctx) (st : St V) : Prop := c.ar.isSome = true → Top1 st (fun F => F.called = true ∧ F.done = false)

/-- When an operation is performed. -/
def Pre : Task V → St V → Prop
  | .exec c _, st => Active c st
  | .evalD _ d, st => d < st.nd
  | .runE _ _ w, st => w = .dirty → st.runs = []
  | .trav _, st | .users _, st | .handlers _, st | .round, st | .flush, st => st.runs = []
  | _, _ => True

theorem Active.top {c : Ctx} {a b : St V} (h : Active c a) (ht : Top a.runs b.runs) : Active c b := by
  intro hc; obtain ⟨F, rest, hr, h1, h2⟩ := h hc
  rw [hr] at ht; obtain ⟨G, hG, _, _, g1, g2, _⟩ := ht
  exact ⟨G, rest, hG, g1.trans h1, g2.trans h2⟩

theorem Active.none {c : Ctx} (h : c.ar = none) (st : St V) : Active c st := by intro hc; rw [h] at hc; cases hc

/-- What `rec` does. -/
structure RecOk (cf : Cfg V) (rec : Task V → St V → Res V) : Prop where
  did : ∀ t st, Inv st → Pre t st → Did cf (isFlow t) (exOf t) st (rec t st).1
  runs : RunsOk rec
  dead : ∀ c e st s o, rec (.destroy c e) st = (s, .ok o) → (s.effs e).dead = true

theorem mic_nd {a b : St V} (m : Mic cf fl a b) : a.nd ≤ b.nd := by
  cases m with
  | ben h => exact h.nd
  | flow _ h => exact h.nd
  | callD d h => obtain ⟨F, rest, hr, _⟩ := h; unfold callD; rw [hr]; exact Nat.le_refl _
  | getSig F rest => unfold getSig; split <;> exact Nat.le_refl _
  | finish h => obtain ⟨F, rest, hr, _⟩ := h; unfold finish; rw [hr]; exact Nat.le_refl _
  | popD d h => obtain ⟨F, rest, hr, _⟩ := h; unfold popD; rw [hr]; exact Nat.le_refl _
  | popE e td r h => obtain ⟨F, rest, hr, _⟩ := h; unfold popE; rw [hr]; exact Nat.le_refl _
  | abortCtl x s w => cases x <;> exact Nat.le_refl _
  | storeD => unfold storeD setVal; dsimp only; split <;> exact Nat.le_refl _
  | _ => exact Nat.le_refl _

/-- An effect that is being destroyed exists. -/
theorem mic_dying {a b : St V} (m : Mic cf fl a b) {e : Nat} (h : (a.effs e).dying = true ∧ e < a.ne) : (b.effs e).dying = true ∧ e < b.ne := by
  have F : ∀ {k : Nat} {r : ER V} {x : St V}, x.effs = fset a.effs k r → x.ne = a.ne → (k = e → r.dying = true) → (x.effs e).dying = true ∧ e < x.ne := by
    intro k r x hx hn hr; rw [hx, hn]; by_cases hk : e = k
    · subst hk; simpa using ⟨hr rfl, h.2⟩
    · rw [fset_ne _ _ hk]; exact h
  cases m with
  | ben g => exact ⟨(g.eff e).dying h.1, by rw [g.ne]; exact h.2⟩
  | flow _ g => exact ⟨(g.eff e).dying h.1, by rw [g.ne]; exact h.2⟩
  | newEff => have := h.2; exact ⟨by simp only [newEff]; rw [fset_ne _ _ (by omega)]; exact h.1, by simp only [newEff]; omega⟩
  | callD d g => obtain ⟨F, rest, hr, _⟩ := g; unfold callD; rw [hr]; exact h
  | getSig F rest => unfold getSig; split <;> exact h
  | finish g => obtain ⟨F, rest, hr, _⟩ := g; unfold finish; rw [hr]; exact h
  | popD d g => obtain ⟨F, rest, hr, _⟩ := g; unfold popD; rw [hr]; exact h
  | popE k td r g => obtain ⟨F', rest, hr, _⟩ := g; unfold popE; rw [hr]; exact F (k := k) rfl rfl (fun hk => by subst hk; exact h.1)
  | abortCtl x s w =>
    cases x with
    | der d => exact h
    | eff k => exact F (k := k) rfl rfl (fun hk => by subst hk; exact h.1)
  | storeD => unfold storeD setVal; dsimp only; split <;> exact h
  | pushE k => exact F (k := k) rfl rfl (fun hk => by subst hk; exact h.1)
  | commitE k => exact F (k := k) rfl rfl (fun hk => by subst hk; exact h.1)
  | untd k => exact F (k := k) rfl rfl (fun hk => by subst hk; exact h.1)
  | susp k => exact F (k := k) rfl rfl (fun hk => by subst hk; exact h.1)
  | clearDeps k => exact F (k := k) rfl rfl (fun hk => by subst hk; exact h.1)
  | kill k => exact F (k := k) rfl rfl (fun hk => by subst hk; exact h.1)
  | _ => exact h

theorem Steps.dying {a b : St V} (h : Steps cf fl a b) {e : Nat} (hd : (a.effs e).dying = true ∧ e < a.ne) :
    (b.effs e).dying = true ∧ e < b.ne := h.keep (P := fun x => (x.effs e).dying = true ∧ e < x.ne) (fun _ _ m h => mic_dying m h) hd

theorem Steps.nd {a b : St V} (h : Steps cf fl a b) : a.nd ≤ b.nd :=
  h.keep (P := fun x => a.nd ≤ x.nd) (fun _ _ m h => Nat.le_trans h (mic_nd m)) (Nat.le_refl _)

variable {rec : Task V → St V → Res V}

/-- An operation whose exceptions do not matter. -/
theorem RecOk.d (H : RecOk cf rec) (t : Task V) {st : St V} (hi : Inv st) (hp : Pre t st) (h1 : isFlow t = false := by rfl)
    (h2 : exOf t = nex := by rfl) : Did cf fl ex st (rec t st).1 := by
  have := H.did t st hi hp; rw [h1, h2] at this; exact this.up.weak

theorem Did.andThen {a : St V} {r : Res V} {f : Out V → St V → Res V} (hi : Inv a) (h : Did cf fl ex a r.1)
    (hf : ∀ o s, r = (s, .ok o) → Inv s → Did cf fl ex a s → Did cf fl ex s (f o s).1) : Did cf fl ex a (andThen r f).1 := by
  obtain ⟨s, x⟩ := r
  cases x with
  | error x => exact h
  | ok o => exact h.trans (hf o s rfl (h.steps.inv hi) h)

theorem did_connect (d : Nat) (st : St V) : Did cf fl ex st (connect d st) :=
  (Did.ben (.setD st d { st.ders d with conn := true } rfl rfl id)).trans (.emit _ (.connect d) rfl)

theorem did_assign (td : Bool) (i : Nat) (v : V) (st : St V) : Did cf fl ex st (assignSrc cf td i v st) := by
  unfold assignSrc; split
  · exact .ben (Ben.views _ st.batch st.tasks)
  · exact .mic (.setSrc td i v) (fun s w => log_ne rfl (by simp))

/-- "If a run requested a signal, abort it", for the reason `w`. -/
theorem did_abortIf (x : Rx) (w : AWhy) (hw : w.names x) {st : St V} (hi : Inv st)
    (hd : ∀ d, w.disconnects d → (st.ctlOf x).isSome = true → (st.ders d).redo = true := by intro d h; rcases h with h | h <;> cases h) :
    Did cf fl (fun s w' => w' = w ∧ ∃ r, Ev.sig r x s ∈ st.log) st (abortIf x w st) := by
  unfold abortIf; split
  · exact .refl _
  · rename_i s hc
    refine ⟨(Mic.abortCtl x s w hc hw (fun d h => hd d h (by rw [hc]; rfl))).one, fun s' w' hn => .inl ?_⟩
    have := New.eq (abortCtl_log x s w st) hn; cases this
    obtain ⟨r, h, _⟩ := hi.s.rctl x s hc
    exact ⟨rfl, r, h⟩

@[simp] theorem abortCtl_ctlOf (x : Rx) (s : Nat) (w : AWhy) (st : St V) : (abortCtl x s w st).ctlOf x = none := by
  cases x <;> simp [abortCtl, St.ctlOf, St.setE, St.setD, St.emit]

@[simp] theorem abortIf_ctlOf (x : Rx) (w : AWhy) (st : St V) : (abortIf x w st).ctlOf x = none := by
  unfold abortIf; split
  · assumption
  · simp

theorem did_execB (H : RecOk cf rec) (c : Ctx) (p : Prog V) {st : St V} (hi : Inv st) (ha : Active c st) :
    Did cf false nex st (execB cf rec c p st).1 := by
  have K : ∀ {s : St V} (q : Prog V), Did cf false nex st s → Top st.runs s.runs → Did cf false nex st (rec (.exec c q) s).1 :=
    fun q h ht => h.trans (H.d (.exec c q) (h.steps.inv hi) (ha.top ht))
  unfold execB
  cases p with
  | ret v => exact .refl _
  | retTd p => exact .refl _
  | throw x => exact .refl _
  | read u s k => exact K _ (H.d (.get c u s) hi trivial) (H.runs _ _).top
  | write u i v k =>
    dsimp only; split
    · exact K _ (.refl _) (.refl _)
    · exact K _ (did_assign _ _ _ _) (by simpa using Top.refl _)
  | mkSrc v k => exact K _ (.ben (.newSrc _ _ _)) (newSrc_top _ _ _)
  | mkDer fn k => exact K _ (.ben (.newDer hi.e _ _ _)) (newDer_top _ _ _ _)
  | mkEff kind fn h k => exact K _ (H.d (.mk c kind fn h) hi trivial) (H.runs _ _).top
  | stop e k =>
    dsimp only; split
    · exact K _ (H.d (.destroy c e) hi trivial) (H.runs _ _).top
    · exact K _ (.refl _) (.refl _)
  | signal k =>
    dsimp only; split
    · rename_i x F rest hc hr
      obtain ⟨G, r', hG, g1, g2⟩ := ha (by rw [hc]; rfl)
      rw [hr] at hG; cases hG
      refine K _ (.mic (.getSig F rest hr g1 g2) (fun s w => ?_)) (getSig_top hr)
      unfold getSig; split <;> exact log_ne rfl (by simp)
    · exact K _ (.refl _) (.refl _)
  | listen s p next => exact K _ (.ben (.addListener _ _ _)) (by simpa using Top.refl _)
  | aborted s k => exact K _ (.refl _) (.refl _)
  | say v next => exact K _ (.emit _ (.say v) rfl) (.refl _)

theorem did_getB (H : RecOk cf rec) (c : Ctx) (u : Bool) (s : Sig) {st : St V} (hi : Inv st) :
    Did cf false nex st (getB cf rec c u s st).1 := by
  unfold getB
  cases s with
  | src i =>
    dsimp only; split
    · exact (Did.ben (.track _ _)).trans (.ben (.stamp _ _))
    · exact .refl _
  | der d =>
    dsimp only; split
    · have h0 : Did cf false nex st (if tracks c u (.der d) st then track (.der d) (st.emit (.get d)) else st.emit (.get d)) := by
        refine (Did.emit st (.get d) rfl).trans ?_
        split
        · exact .ben (.track _ _)
        · exact .refl _
      refine Did.andThen hi ?_ (fun o s1 _ h1 _ => Did.andThen h1 ?_ (fun o s2 _ h2 _ => ?_))
      · have h1 : Did cf false nex st (if (!(st.ders d).conn && !u && st.connected c.ar) = true then
            connect d (if tracks c u (.der d) st then track (.der d) (st.emit (.get d)) else st.emit (.get d))
            else if tracks c u (.der d) st then track (.der d) (st.emit (.get d)) else st.emit (.get d)) := by
          split
          · exact h0.trans (did_connect _ _)
          · exact h0
        exact h1.trans (H.d (.update c d) (h1.steps.inv hi) trivial)
      · split
        · exact H.d (.reconn c d) h1 trivial
        · exact .refl _
      · split
        · exact .ben (.stamp _ _)
        · exact .refl _
    · exact .refl _

theorem did_updateB (H : RecOk cf rec) (c : Ctx) (d : Nat) {st : St V} (hi : Inv st) :
    Did cf false nex st (updateB rec c d st).1 := by
  unfold updateB
  split
  · exact .refl _
  rename_i hd
  split
  · exact .refl _
  split
  · exact H.d (.evalD c d) hi (Nat.lt_of_not_le hd)
  · have h0 : Did cf false nex st (st.emit (.check d)) := .emit _ _ rfl
    refine Did.andThen hi (h0.trans (H.d (.check c _) (h0.steps.inv hi) trivial)) (fun o s1 _ h1 g => ?_)
    split
    · exact H.d (.evalD c d) h1 (Nat.lt_of_lt_of_le (Nat.lt_of_not_le hd) g.steps.nd)
    · exact .mic (.setClean d) (fun s w => log_ne rfl (by simp))

theorem did_handled (H : RecOk cf rec) (c : Ctx) (o : Option Nat) (q : Res V) (hi : Inv q.1) (h : Top1 q.1 (fun F => F.called = true)) :
    Did cf false nex q.1 (handled rec c o q).1 := by
  have h0 : Did cf false nex q.1 (finish q.1) := .mic (.finish h) (fun s w => by
    obtain ⟨F, rest, hr, _⟩ := h; unfold finish; rw [hr]; exact log_ne rfl (by simp))
  unfold handled; split
  · exact h0
  · exact h0.trans (H.d (.handle c _ o) (h0.steps.inv hi) trivial)

theorem did_settleD (H : RecOk cf rec) (c : Ctx) (d : Nat) (F : Run) {st : St V} (hi : Inv st) :
    Did cf false nex st (settleD rec c d F st).1 := by
  unfold settleD; split
  · have h0 : Did cf false nex st (addReacts (.der d) (F.acc.map (·.1)) (commitD d F st)) := .ben ((Ben.commitD _ _ _).trans (.addReacts _ _ _))
    exact h0.trans (H.d (.drop c _ _) (h0.steps.inv hi) trivial)
  · exact .ben (.commitD _ _ _)

theorem did_settleE (H : RecOk cf rec) (c : Ctx) (e : Nat) (F : Run) {st : St V} (hi : Inv st)
    (h : Top1 st (fun G => G.rx = .eff e)) : Did cf false nex st (settleE rec c e F st).1 := by
  unfold settleE; split
  · exact .refl _
  · have h0 : Did cf false nex st (addReacts (.eff e) (F.acc.map (·.1)) (commitE e F st)) :=
      (Did.mic (.commitE e F h) (fun _ _ => log_ne' rfl)).trans (.ben (.addReacts _ _ _))
    exact h0.trans (H.d (.drop c _ _) (h0.steps.inv hi) trivial)

/-- The signal of the innermost run is aborted when the run ends. -/
theorem did_late (s : Option Nat) (w : AWhy) {st : St V} (h : ∀ t, s = some t → Top1 st (fun F => F.ctl = some t ∧ F.done = true ∧ w.names F.rx))
    (hd : ∀ d, w.disconnects d → s.isSome = true → (st.ders d).redo = true := by intro d h; rcases h with h | h <;> cases h) :
    Did cf fl (fun _ w' => w' = w) st (abortLate s w st) := by
  unfold abortLate; split
  · exact .refl _
  · rename_i s
    refine ⟨(Mic.abortTop s w (h s rfl) (fun d h => hd d h rfl)).one, fun s' w' hn => .inl ?_⟩
    have := New.eq (b := abortTop s w st) rfl hn; cases this; rfl

theorem did_staleLate (d : Nat) (s : Option Nat) {st : St V} (hd : d < st.nd) : Did cf fl ex st (staleLate d s st) := by
  unfold staleLate; split
  · exact .mic (.setStale d hd) (fun s w => log_ne' rfl)
  · exact .refl _

theorem did_evalTail (H : RecOk cf rec) (c : Ctx) (d : Nat) (owner : Option Nat) (fn : Prog V) {st : St V} (hi : Inv st)
    {F : Run} {rest : List Run} (hr : st.runs = F :: rest) (hx : F.rx = .der d) (hu : F.called = true) (hdn : F.done = false) :
    Did cf false (fun _ w => w = .cut d) st (evalTail cf rec c d owner fn st).1 := by
  unfold evalTail; dsimp only
  have h6 := H.d (cf := cf) (fl := false) (ex := fun _ w => w = .cut d) (.exec (ctxD c owner d) fn) hi (fun _ => ⟨_, _, hr, hu, hdn⟩)
  have r6 := (H.runs (.exec (ctxD c owner d) fn) st).top
  rw [hr] at r6
  generalize rec (.exec (ctxD c owner d) fn) st = q at h6 r6 ⊢
  obtain ⟨G, r6, f1, f2, f3, f4⟩ := top_cons r6
  rw [r6]; dsimp only
  have h7 := h6.trans (did_handled H c owner q (h6.steps.inv hi) ⟨G, _, r6, f3.trans hu⟩).weak
  have r7 := handled_runs H.runs c owner q r6
  generalize handled rec c owner q = h at h7 r7 ⊢
  have h8 := h7.trans (did_settleD H c d G (h7.steps.inv hi)).weak
  have r8 := (settleD_runs H.runs c d G h.1).trans r7
  generalize settleD rec c d G h.1 = r at h8 r8 ⊢
  have hdn : d < r.1.nd := (h8.steps.inv hi).e.runD _ (by rw [r8]; exact List.mem_cons_self) d (f2.trans hx)
  have h9 := (h8.trans (did_staleLate d (lateD G r.1) hdn)).trans (did_late (cf := cf) (fl := false) (lateD G r.1) (.cut d) (st := staleLate d (lateD G r.1) r.1)
    (fun t ht => ⟨_, _, (staleLate_runs _ _ _).trans r8, by
      unfold lateD at ht; split at ht
      · exact ⟨ht, rfl, f2.trans hx⟩
      · cases ht⟩)
    (fun k hk hs => by
      rcases hk with hk | hk <;> cases hk
      unfold staleLate; rw [ite_eq_left hs]; simp [setStale, St.setD]))
  have r9 : ∃ K, (abortLate (lateD G r.1) (.cut d) (staleLate d (lateD G r.1) r.1)).runs = K :: rest ∧ K.rx = .der d ∧ K.called = true ∧ K.done = true ∧
      (K.ctl ≠ none → K.id ∉ (abortLate (lateD G r.1) (.cut d) (staleLate d (lateD G r.1) r.1)).cut) := by
    unfold lateD; split
    · cases hct : G.ctl with
      | none => exact ⟨_, r8, f2.trans hx, f3.trans hu, rfl, fun h => absurd hct h⟩
      | some t => exact ⟨{ G with done := true, ctl := none }, by simp [abortLate, r8, onTop], f2.trans hx, f3.trans hu, rfl, fun h => absurd rfl h⟩
    · rename_i hn; exact ⟨_, r8, f2.trans hx, f3.trans hu, rfl, fun _ hm => hn (List.contains_iff_mem.mpr hm)⟩
  generalize r.1.lsOf (lateD G r.1) = ls
  generalize abortLate (lateD G r.1) (.cut d) (staleLate d (lateD G r.1) r.1) = s9 at h9 r9 ⊢
  obtain ⟨K, r9, g1, g2, g3, g4⟩ := r9
  have h10 := h9.trans (.mic (.popD d ⟨K, _, r9, g1, g2, g3, g4⟩) (fun s w => by unfold popD; rw [r9]; exact log_ne' rfl))
  have h11 := h10.trans (H.d (.fire c.td ls) (h10.steps.inv hi) trivial)
  refine Did.andThen hi h11 (fun o s _ _ _ => .mic (.storeD d _) (fun s w => ?_))
  unfold storeD; rw [emit_log, setVal_log]; exact log_ne rfl (by simp)

theorem did_evalB (H : RecOk cf rec) (c : Ctx) (d : Nat) {st : St V} (hi : Inv st) (hd : d < st.nd) :
    Did cf false nex st (evalB cf rec c d st).1 := by
  have R : ∀ (t : Task V) (s : St V), silent t = true → (rec t s).1.runs = s.runs := fun t s h => H.runs.eq t s h
  unfold evalB; dsimp only
  split
  · exact .mic (.inertD d) (fun s w => log_ne rfl (by simp))
  split
  · exact .refl _
  rename_i hev
  have h1 : DidE cf false (.renew d st.nr) st (pushD d st) :=
    ⟨.mic (.pushD d (by simpa using hev) hd) (fun s w => log_ne rfl (by simp)), .one rfl⟩
  have h2 := h1.trans (H.d (cf := cf) (fl := false) (ex := nex) (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) (h1.did.steps.inv hi) trivial)
  have r2 := R (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) (pushD d st) rfl
  generalize rec (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) (pushD d st) = q0 at h2 r2 ⊢
  have i2 := h2.did.steps.inv hi
  have t2 : q0.1.runs = { id := st.nr, rx := .der d } :: st.runs := r2
  split
  · exact h2.did.trans (.mic (.popRun ⟨_, _, t2, rfl⟩) (fun _ _ => log_ne' rfl))
  have h3 := h2.next (did_abortIf (cf := cf) (fl := false) (.der d) .rerun trivial i2) (fun s w ⟨hw, r, hr⟩ n x => by
    subst hw; exact .inr ⟨d, st.nr, r, n, x.mem hr⟩)
  have r3 : (abortIf (.der d) .rerun q0.1).runs = _ := (abortIf_runs _ _ _).trans t2
  have c3 : (abortIf (.der d) .rerun q0.1).ctlOf (.der d) = none := abortIf_ctlOf _ _ _
  generalize (q0.1.lsOf (q0.1.ctlOf (.der d))) = ls
  generalize abortIf (.der d) .rerun q0.1 = s3 at h3 r3 c3 ⊢
  have r4 := callD_runs (d := d) r3
  have h4 := h3.trans (.mic (.callD d ⟨_, _, r3, rfl, rfl⟩ c3) (fun s w => by unfold callD; rw [r3]; exact log_ne rfl (by simp)))
  generalize callD d s3 = s4 at h4 r4 ⊢
  have h5 := h4.trans (H.d (.fire c.td ls) (h4.did.steps.inv hi) trivial)
  have r5 := (R (.fire c.td ls) s4 rfl).trans r4
  exact (h5.next (did_evalTail H c d _ _ (h5.did.steps.inv hi) r5 rfl rfl rfl) (fun s w hw n _ => by subst hw; exact ⟨st.nr, n⟩)).did

theorem DidE.andThen {ev : Ev V} {a : St V} {r : Res V} {f : Out V → St V → Res V} (hi : Inv a) (h : DidE cf fl ev a r.1)
    (hf : ∀ o s, r = (s, .ok o) → Inv s → DidE cf fl ev a s → Did cf fl nex a (f o s).1) : Did cf fl nex a (andThen r f).1 := by
  obtain ⟨s, x⟩ := r
  cases x with
  | error x => exact h.did
  | ok o => exact hf o s rfl (h.did.steps.inv hi) h

theorem ready_spec {w : Why} {r : ER V} (h : ready w r = true) : r.dead = false ∧ r.td = none ∧
    (r.pending = true ∨ r.susp = true ∨ w = .dirty) := by
  unfold ready at h; simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  cases w with
  | first => exact .inl h.2
  | resume d => exact .inr (.inl h.2)
  | dirty => exact .inr (.inr rfl)

theorem abortIf_eff (e : Nat) (w : AWhy) (st : St V) : ∃ c, (abortIf (.eff e) w st).effs e = { st.effs e with ctl := c } := by
  unfold abortIf; split
  · exact ⟨(st.effs e).ctl, rfl⟩
  · exact ⟨none, by simp [abortCtl, St.setE, St.emit]⟩

theorem did_runTail (H : RecOk cf rec) (c : Ctx) (e : Nat) (kind : EKind) (fn : Prog V) {st : St V} (hi : Inv st)
    {F : Run} {rest : List Run} (hr : st.runs = F :: rest) (hx : F.rx = .eff e) (hu : F.called = true) (hdn : F.done = false) :
    Did cf false (fun _ w => w = .late e) st (runTail rec c e kind fn st).1 := by
  unfold runTail; dsimp only
  have h6 := H.d (cf := cf) (fl := false) (ex := fun _ w => w = .late e) (.exec (ctxE c e kind) fn) hi (fun _ => ⟨_, _, hr, hu, hdn⟩)
  have r6 := (H.runs (.exec (ctxE c e kind) fn) st).top
  rw [hr] at r6
  generalize rec (.exec (ctxE c e kind) fn) st = q at h6 r6 ⊢
  obtain ⟨G, r6, f1, f2, f3, f4⟩ := top_cons r6
  rw [r6]; dsimp only
  have h7 := h6.trans (did_handled H c (some e) q (h6.steps.inv hi) ⟨G, _, r6, f3.trans hu⟩).weak
  have r7 := handled_runs H.runs c (some e) q r6
  generalize handled rec c (some e) q = h at h7 r7 ⊢
  have h8 := h7.trans (did_settleE H ⟨some e, none, c.td, c.vw⟩ e G (h7.steps.inv hi) ⟨_, _, r7, f2.trans hx⟩).weak
  have r8 := (settleE_runs H.runs ⟨some e, none, c.td, c.vw⟩ e G h.1).trans r7
  generalize settleE rec ⟨some e, none, c.td, c.vw⟩ e G h.1 = r at h8 r8 ⊢
  have h9 := h8.trans (did_late (cf := cf) (fl := false) (lateE e G r.1) (.late e) (st := r.1) (fun t ht => ⟨_, _, r8, by
    unfold lateE at ht; split at ht
    · exact ⟨ht, rfl, f2.trans hx⟩
    · cases ht⟩))
  have r9 : ∃ K, (abortLate (lateE e G r.1) (.late e) r.1).runs = K :: rest ∧ K.rx = .eff e ∧ K.called = true ∧ K.done = true := by
    unfold lateE; split
    · cases hct : G.ctl with
      | none => exact ⟨_, r8, f2.trans hx, f3.trans hu, rfl⟩
      | some t => exact ⟨{ G with done := true, ctl := none }, by simp [abortLate, r8, onTop], f2.trans hx, f3.trans hu, rfl⟩
    · exact ⟨_, r8, f2.trans hx, f3.trans hu, rfl⟩
  generalize r.1.lsOf (lateE e G r.1) = ls
  generalize abortLate (lateE e G r.1) (.late e) r.1 = s9 at h9 r9 ⊢
  obtain ⟨K, r9, g1, g2, g3⟩ := r9
  have h10 := h9.trans (.mic (.popE e (fnOf h.2) q.2.isOk ⟨K, _, r9, g1, g2, g3⟩) (fun s w => by unfold popE; rw [r9]; exact log_ne' rfl))
  have h11 := h10.trans (H.d (.fire c.td ls) (h10.steps.inv hi) trivial)
  refine Did.andThen hi h11 (fun o s _ i12 _ => Did.andThen i12 (.refl _) (fun o s _ i13 _ => ?_))
  split
  · exact H.d (.tear c e) i13 trivial
  · exact .refl _

/-- The state in which the function of an effect that is `ready` is called. -/
theorem run_push (e : Nat) (w : Why) {st : St V} (hi : Inv st) (hw : w = .dirty → st.runs = []) (hr : ready w (st.effs e) = true) :
    Did cf false (fun s w' => w' = .rerun ∧ ∃ r, Ev.sig r (.eff e) s ∈ st.log) st (pushE e w (abortIf (.eff e) .rerun st)) ∧
    New st (pushE e w (abortIf (.eff e) .rerun st)) (.start e (abortIf (.eff e) .rerun st).nr w) ∧
    (pushE e w (abortIf (.eff e) .rerun st)).runs = { id := (abortIf (.eff e) .rerun st).nr, rx := .eff e, called := true } :: st.runs := by
  obtain ⟨y1, y2, y3⟩ := ready_spec hr
  have h3 := did_abortIf (cf := cf) (fl := false) (.eff e) .rerun trivial hi
  have r3 : (abortIf (.eff e) .rerun st).runs = st.runs := abortIf_runs _ _ _
  have c3 : (abortIf (.eff e) .rerun st).ctlOf (.eff e) = none := abortIf_ctlOf _ _ _
  obtain ⟨c0, e3⟩ := abortIf_eff e .rerun st
  refine ⟨h3.trans (.mic (.pushE e w ?_ (by rw [e3]; exact y1) (by rw [e3]; exact y2) c3) (fun s w => log_ne rfl (by simp))),
    (New.one rfl).left h3.steps.ext, by rw [pushE_runs, r3]⟩
  rw [e3, r3]; exact y3.imp id (Or.imp id hw)

theorem did_runGo (H : RecOk cf rec) (c : Ctx) (e : Nat) (w : Why) {st : St V} (hi : Inv st) (hw : w = .dirty → st.runs = []) :
    Did cf false (fun s w' => w' = .rerun ∧ ∃ r, Ev.sig r (.eff e) s ∈ st.log) st (runGo rec c e w st).1 ∧
    (ready w (st.effs e) = true → ∃ r, New st (runGo rec c e w st).1 (.start e r w)) := by
  unfold runGo; split
  · rename_i h; exact ⟨.refl _, fun h' => by simp [h'] at h⟩
  rename_i hr
  obtain ⟨h4, n4, r4⟩ := run_push (cf := cf) e w hi hw (by simpa using hr)
  generalize st.lsOf (st.ctlOf (.eff e)) = ls
  have h5 := H.d (cf := cf) (fl := false) (ex := fun s w' => w' = .rerun ∧ ∃ r, Ev.sig r (.eff e) s ∈ st.log) (.fire c.td ls) (h4.steps.inv hi) trivial
  have r5 := (H.runs.eq (.fire c.td ls) (pushE e w (abortIf (.eff e) .rerun st)) rfl).trans r4
  have h6 := h4.trans h5
  have h7 := did_runTail H c e (st.effs e).kind (st.effs e).fn (h6.steps.inv hi) r5 rfl rfl rfl
  have n7 := (n4.right h5.steps.ext).right h7.steps.ext
  exact ⟨h6.next h7 (fun s w' h => .inr (by subst h; exact ⟨_, w, n7⟩)), fun _ => ⟨_, n7⟩⟩

theorem did_runB (H : RecOk cf rec) (c : Ctx) (e : Nat) (w : Why) {st : St V} (hi : Inv st) (hw : w = .dirty → st.runs = []) :
    Did cf false nex st (runB rec c e w st).1 := by
  have R : ∀ (t : Task V) (s : St V), silent t = true → (rec t s).1.runs = s.runs := fun t s h => H.runs.eq t s h
  unfold runB; dsimp only
  split
  · exact .refl _
  have h0 : DidE cf false (.rerun e w) st (clearKids e (st.emit (.rerun e w))) :=
    ⟨(Did.emit st (.rerun e w) rfl).trans (.ben (.setE _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩)), .one rfl⟩
  have h1 := h0.next (H.did (.destroyL ⟨some e, none, c.td, c.vw⟩ e (st.effs e).kids) _ (h0.did.steps.inv hi) trivial)
    (fun s w' ⟨x, hx⟩ n _ => by subst hx; exact .inr (.inl ⟨w, n⟩))
  have r1 := R (.destroyL ⟨some e, none, c.td, c.vw⟩ e (st.effs e).kids) (clearKids e (st.emit (.rerun e w))) rfl
  refine DidE.andThen hi h1 (fun o s1 hs1 i1 h1 => ?_)
  rw [hs1] at r1
  have h2 : DidE cf false (.rerun e w) st (if w = .dirty then rec (.tear ⟨some e, none, c.td, c.vw⟩ e) s1 else (s1, .ok .unit) : Res V).1 := by
    split
    · exact h1.trans (H.d (.tear _ e) i1 trivial)
    · exact h1
  have r2 : (if w = .dirty then rec (.tear ⟨some e, none, c.td, c.vw⟩ e) s1 else (s1, .ok .unit) : Res V).1.runs = st.runs := by
    split
    · exact (R _ _ rfl).trans r1
    · exact r1
  refine DidE.andThen hi h2 (fun o s2 hs2 i2 h2 => ?_)
  rw [hs2] at r2
  exact (h2.next (did_runGo H c e w i2 (fun h => r2.trans (hw h))).1 (fun s w' ⟨hw, r, hr⟩ n x => by
    subst hw; exact .inl ⟨e, w, r, n, x.mem hr⟩)).did

theorem did_takeTd (e : Nat) (st : St V) : Did cf fl ex st (takeTd e st) :=
  (Did.mic (.untd e) (fun _ _ => log_ne' rfl)).trans (.emit _ (.td e) rfl)

theorem did_suspE (e : Nat) (st : St V) (h : (st.effs e).td.isSome = true ∨ (st.effs e).ctl.isSome = true) :
    DidE cf fl (.susp e) st (suspE e st) :=
  ⟨(Did.mic (.susp e h) (fun _ _ => log_ne' rfl)).trans (.emit _ (.susp e) rfl), .one rfl⟩

/-- SuspendOwnedEffects aborts the signal of the effect itself for the reason `susp`. -/
theorem did_suspB (H : RecOk cf rec) (c : Ctx) (d e : Nat) {st : St V} (hi : Inv st) :
    Did cf false (fun _ w => ∃ e, w = .susp d e) st (suspB rec c d e st).1 := by
  unfold suspB; dsimp only
  split
  · exact .refl _
  rename_i hg
  have hg : (st.effs e).td.isSome = true ∨ (st.effs e).ctl.isSome = true := by
    cases h1 : (st.effs e).td <;> cases h2 : (st.effs e).ctl <;> simp_all
  have h0 := did_suspE (cf := cf) (fl := false) e st hg
  have h1 : DidE cf false (.susp e) st (suspTd rec c e (st.effs e).td st).1 := by
    unfold suspTd; split
    · exact h0
    · have h1 := h0.trans (.emit _ (.td e) rfl)
      exact h1.trans (H.d (.exec (ctxS c) _) (h1.did.steps.inv hi) (.none rfl _))
  generalize suspTd rec c e (st.effs e).td st = r1 at h1 ⊢
  obtain ⟨s1, x⟩ := r1
  cases x with
  | error x => exact h1.did.weak
  | ok o =>
  have i1 := h1.did.steps.inv hi
  have h2 : Did cf false (fun _ w => ∃ e, w = .susp d e) s1 (if (s1.effs e).ctl = (st.effs e).ctl then abortIf (.eff e) (.susp d e) s1 else s1) := by
    split
    · exact (did_abortIf (.eff e) (.susp d e) rfl i1).absorb (fun s w h => .inl ⟨e, h.1⟩)
    · exact .refl _
  have h2 := h1.did.weak.trans h2
  have h3 := h2.trans (H.d (.fire c.td (if (s1.effs e).ctl = (st.effs e).ctl then s1.lsOf (st.effs e).ctl else [])) (h2.steps.inv hi) trivial)
  have h4 := h3.trans (H.d (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) (h3.steps.inv hi) trivial)
  change Did cf false _ st (andThen (rec (.drop c (.eff e) ((st.effs e).deps.map (·.sig)))
    (rec (.fire c.td (if (s1.effs e).ctl = (st.effs e).ctl then s1.lsOf (st.effs e).ctl else []))
      (if (s1.effs e).ctl = (st.effs e).ctl then abortIf (.eff e) (.susp d e) s1 else s1)).1)
    (fun _ s => rec (.destroyL c e (st.effs e).kids) s)).1
  generalize hq : rec (.fire c.td (if (s1.effs e).ctl = (st.effs e).ctl then s1.lsOf (st.effs e).ctl else []))
    (if (s1.effs e).ctl = (st.effs e).ctl then abortIf (.eff e) (.susp d e) s1 else s1) = q at h3 h4 ⊢
  have x4 : Ext s1 (rec (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) q.1).1 := by
    have g2 : Did cf false (fun _ w => ∃ e, w = .susp d e) s1 (if (s1.effs e).ctl = (st.effs e).ctl then abortIf (.eff e) (.susp d e) s1 else s1) := by
      split
      · exact (did_abortIf (.eff e) (.susp d e) rfl i1).absorb (fun s w h => .inl ⟨e, h.1⟩)
      · exact .refl _
    have g3 := g2.trans (H.d (.fire c.td (if (s1.effs e).ctl = (st.effs e).ctl then s1.lsOf (st.effs e).ctl else [])) (g2.steps.inv i1) trivial)
    rw [hq] at g3
    exact (g3.trans (H.d (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) (g3.steps.inv i1) trivial)).steps.ext
  have n4 := h1.new.right x4
  generalize rec (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) q.1 = r4 at h4 n4 ⊢
  obtain ⟨s4, y⟩ := r4
  cases y with
  | error y => exact h4
  | ok o =>
    exact h4.next (H.did (.destroyL c e (st.effs e).kids) s4 (h4.steps.inv hi) trivial).up (fun s w ⟨x, hx⟩ => by
      subst hx; exact .inr (.inr (.inr (.inl (n4.right (H.did (.destroyL c e (st.effs e).kids) s4 (h4.steps.inv hi) trivial).steps.ext)))))

theorem did_staleIf (k : Nat) {st : St V} (hi : Inv st) : Did cf fl ex st (staleIf k st) := by
  unfold staleIf; split
  · rename_i h
    refine .mic (.setStale k (Nat.lt_of_not_le (fun hk => ?_))) (fun s w => log_ne' rfl)
    rw [(hi.e.freshD k hk).1] at h; cases h
  · exact .refl _

/-- A derived that has a signal is `dirty` when a disconnection aborts the signal. -/
theorem staleIf_redo (k : Nat) (st : St V) : ∀ d, (AWhy.disc k).disconnects d → ((staleIf k st).ctlOf (.der k)).isSome = true →
    ((staleIf k st).ders d).redo = true := by
  intro d h hs
  rcases h with h | h <;> cases h
  unfold staleIf at hs ⊢; split
  · simp [setStale, St.setD]
  · rename_i hn; rw [ite_eq_right hn] at hs; exact absurd hs hn

theorem did_dropB (H : RecOk cf rec) (c : Ctx) (rx : Rx) (k : Nat) {st : St V} (hi : Inv st) :
    Did cf false nex st (dropB rec c rx k st).1 := by
  unfold dropB; dsimp only
  have h0 : Did cf false nex st (delReact rx k st) := .ben (.setD _ _ _ rfl rfl id)
  split
  rotate_left
  · exact h0
  have h1 : Did cf false nex st (staleIf k (delReact rx k st)) := h0.trans (did_staleIf k (h0.steps.inv hi))
  have h2 := did_abortIf (cf := cf) (fl := false) (.der k) (.disc k) rfl (h1.steps.inv hi) (staleIf_redo k _)
  have c2 : (abortIf (.der k) (.disc k) (staleIf k (delReact rx k st))).ctlOf (.der k) = none := abortIf_ctlOf _ _ _
  generalize (delReact rx k st).lsOf ((delReact rx k st).ctlOf (.der k)) = ls
  generalize abortIf (.der k) (.disc k) (staleIf k (delReact rx k st)) = s2 at h2 c2 ⊢
  have h3 : DidE cf false (.disc k) st (disconnect k (cutRun k s2)) := by
    have h3 : DidE cf false (.disc k) s2 (disconnect k (cutRun k s2)) := ⟨.mic (.disc k c2) (fun s w => log_ne rfl (by simp)), .one rfl⟩
    have n3 := h3.new.left (h1.steps.ext.trans h2.steps.ext)
    exact ⟨h1.next (h2.trans h3.did.weak) (fun s w h => .inr (by rw [h.1]; exact n3)), n3⟩
  have h4 := h3.trans (H.d (.fire c.td ls) (h3.did.steps.inv hi) trivial)
  generalize rec (.fire c.td ls) (disconnect k (cutRun k s2)) = q at h4 ⊢
  have h5 := h4.next (H.did (.suspend c k (q.1.ders k).owned) q.1 (h4.did.steps.inv hi) trivial) (fun s w ⟨x, hx⟩ n _ => by subst hx; exact n)
  exact DidE.andThen hi h5 (fun o s _ i _ => ‹DidE cf false (.disc k) st s›.did.trans (H.d (.drop c (.der k) _) i trivial))

theorem did_body (H : RecOk cf rec) (t : Task V) {st : St V} (hi : Inv st) (hp : Pre t st) :
    Did cf (isFlow t) (exOf t) st (body cf rec t st).1 := by
  have R : ∀ (t : Task V) (s : St V), silent t = true → (rec t s).1.runs = s.runs := fun t s h => H.runs.eq t s h
  unfold body
  split
  · exact did_execB H _ _ hi hp
  · exact .refl _
  · rename_i td p ps
    have h1 := H.d (cf := cf) (fl := false) (ex := nex) (.exec (ctxA td) p) hi (.none rfl _)
    exact h1.trans (H.d (.fire td ps) (h1.steps.inv hi) trivial)
  · exact did_getB H _ _ _ hi
  · exact did_updateB H _ _ hi
  · exact .refl _
  · split
    · split
      · exact H.d (.check _ _) hi trivial
      · exact .refl _
    · refine Did.andThen hi (H.d (.update _ _) hi trivial) (fun o s _ i _ => ?_)
      split
      · exact H.d (.check _ _) i trivial
      · exact .refl _
  · exact did_evalB H _ _ hi hp
  · split
    · exact .refl _
    · rename_i c d _ e _ _
      refine Did.andThen hi (H.d (.destroy _ _) hi trivial) (fun o s hs i _ => ?_)
      have h1 : Did cf false nex s (popOwned d e s) := .ben (.setD _ _ _ rfl rfl id (fun x hx => by
        by_cases h : x = e
        · subst h; exact .inr (H.dead _ _ _ _ _ hs)
        · exact .inl (List.mem_filter.mpr ⟨hx, by simpa using h⟩)))
      exact h1.trans (H.d (.destroyOwned _ _) (h1.steps.inv i) trivial)
  · exact did_runB H _ _ _ hi hp
  · -- mk
    split
    · exact .refl _
    rename_i c kind fn h _ _
    have h1 : Did cf false nex st (addOwned c.ar kind st.ne (newEff kind fn h c.ae st)) :=
      (Did.mic (.newEff kind fn h c.ae) (fun _ _ => log_ne' rfl)).trans (.ben (.addOwned _ _ _ _))
    dsimp only; split
    · exact h1.trans (.ben (.attach _ _ _))
    · have h2 := h1.trans (H.d (.runE c st.ne .first) (h1.steps.inv hi) (fun h => by cases h))
      split
      · exact h2.trans (.ben (.attach _ _ _))
      · exact h2.trans (Did.andThen (h2.steps.inv hi) (H.d (.destroy c st.ne) (h2.steps.inv hi) trivial) (fun _ _ _ _ _ => .refl _))
  · -- destroy
    split
    · exact .refl _
    rename_i c e hdd
    have hlt : e < st.ne := Nat.lt_of_not_le (fun h => hdd (hi.e.fresh e h).2.1)
    have h1 : DidE cf false (.destroying e) st (beginDestroy e st) :=
      ⟨(Did.ben (.setE st e { st.effs e with kids := [], dying := true } ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩)).trans (.emit _ (.destroying e) rfl), .one rfl⟩
    have h1' := H.did (.destroyL c e (st.effs e).kids) _ (h1.did.steps.inv hi) trivial
    have h2 := h1.next h1' (fun s w ⟨x, hx⟩ n _ => by subst hx; exact .inl n)
    refine DidE.andThen hi h2 (fun o s2 hs2 i2 h2 => ?_)
    refine h2.did.trans ?_
    have hy : (s2.effs e).dying = true := by
      have := (h1'.steps.dying (e := e) ⟨by simp [beginDestroy, St.setE, St.emit], hlt⟩).1
      rw [show (rec (.destroyL c e (st.effs e).kids) (beginDestroy e st)).1 = s2 by rw [‹rec (.destroyL c e (st.effs e).kids) (beginDestroy e st) = _›]] at this
      exact this
    have h3 : Did cf false nex s2 (clearDeps e s2) := .mic (.clearDeps e hy) (fun _ _ => log_ne' rfl)
    refine Did.andThen i2 (h3.trans (H.d (.drop c (.eff e) _) (h3.steps.inv i2) trivial)) (fun o s4 _ i4 _ => ?_)
    refine Did.andThen i4 (H.d (.tear c e) i4 trivial) (fun o s5 _ i5 _ => ?_)
    exact (Did.mic (.kill e) (fun _ _ => log_ne' rfl)).trans (.emit _ (.dead e) rfl)
  · exact .refl _
  · -- destroyL
    rename_i c p e es
    split
    · exact H.did (.destroyL c p es) st hi trivial
    have h1 : Did cf false (exOf (V := V) (.destroyL c p (e :: es))) st (abortIf (.eff e) (.kid p e) st) :=
      (did_abortIf (.eff e) (.kid p e) rfl hi).absorb (fun s w h => .inl ⟨e, h.1⟩)
    have h2 := h1.trans (H.d (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) (h1.steps.inv hi) trivial)
    dsimp only; split
    · have h3 := h2.trans (.ben (.setE _ e { (rec (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) (abortIf (.eff e) (.kid p e) st)).1.effs e with parent := none } ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩))
      exact h3.trans (H.did (.destroyL c p es) _ (h3.steps.inv hi) trivial)
    · refine h2.trans (Did.andThen (h2.steps.inv hi) (H.d (.destroy c e) (h2.steps.inv hi) trivial) (fun o s _ i _ => ?_))
      exact H.did (.destroyL c p es) _ i trivial
  · -- tear
    split
    · exact .refl _
    rename_i c e _ p _
    have h1 := did_takeTd (cf := cf) (fl := false) (ex := nex) e st
    have h2 := h1.trans (H.d (.exec (ctxT c) p) (h1.steps.inv hi) (.none rfl _))
    dsimp only; split
    · exact h2
    · exact h2.trans (H.d (.invoke c _ _) (h2.steps.inv hi) trivial)
  · exact .refl _
  · exact H.d (.drop _ _ _) hi trivial
  · exact Did.andThen hi (did_dropB H _ _ _ hi) (fun o s _ i _ => H.d (.drop _ _ _) i trivial)
  · exact .refl _
  · rename_i c d e es
    exact Did.andThen hi (did_suspB H _ _ _ hi) (fun o s _ i _ => H.did (.suspend c d es) s i trivial)
  · exact .refl _
  · split
    · exact Did.andThen hi (H.d (.runE _ _ _) hi (fun h => by cases h)) (fun o s _ i _ => H.d (.resume _ _ _) i trivial)
    · exact H.d (.resume _ _ _) hi trivial
  · rename_i c d
    have h1 : Did cf false nex st (st.emit (.connect d)) := .emit _ _ rfl
    refine Did.andThen hi (h1.trans (H.d (.resume c d _) (h1.steps.inv hi) trivial)) (fun o s _ i _ => ?_)
    have h2 := did_connect (cf := cf) (fl := false) (ex := nex) d s
    exact h2.trans (H.d (.relink c d _) (h2.steps.inv i) trivial)
  · exact .refl _
  · rename_i c d p ps
    have h1 : Did cf false nex st (addReact (.der d) p.sig st) := .ben (.addReact _ _ _)
    dsimp only; split
    · exact h1.trans (H.d (.relink c d ps) (h1.steps.inv hi) trivial)
    · split
      · exact h1.trans (H.d (.relink c d ps) (h1.steps.inv hi) trivial)
      · exact h1.trans (Did.andThen (h1.steps.inv hi) (H.d (.reconn c _) (h1.steps.inv hi) trivial) (fun o s _ i _ => H.d (.relink c d ps) i trivial))
  · exact .refl _
  · split
    · exact .refl _
    · exact H.d (.invoke _ _ _) hi trivial
  · exact .refl _
  · split
    · exact .refl _
    split
    · exact .refl _
    split
    · exact .refl _
    rename_i c x e _ _ b _ _
    have h1 : DidE cf false (.caught b x) st (catchB b x st) :=
      ⟨((Did.ben (Ben.views st.view st.batch (st.tasks ++ [(b, x)]))).trans
        (.ben (.setE _ b { st.effs b with kids := [] } ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩))).trans (.emit _ (.caught b x) rfl), .one rfl⟩
    have h2 := h1.next (H.did (.destroyL c b (st.effs b).kids) _ (h1.did.steps.inv hi) trivial) (fun s w ⟨y, hy⟩ n _ => by
      subst hy; exact .inr (.inr (.inr ⟨x, n⟩)))
    exact DidE.andThen hi h2 (fun _ _ _ _ h => h.did)
  · exact .refl _
  · -- trav
    rename_i e es
    have hp : st.runs = [] := hp
    split
    · exact H.did (.trav es) st hi hp
    have h1 : Did cf true nex st (reach e st) := .mic (.flow rfl (.refl _)) (fun _ _ => log_ne' rfl)
    have i1 := h1.steps.inv hi
    dsimp only; split
    · refine h1.trans (Did.andThen i1 (H.d (.check .top _) i1 trivial) (fun o s2 hs2 i2 _ => ?_))
      have r2 : s2.runs = [] := by have := R (.check .top ((reach e st).effs e).deps) (reach e st) rfl; rw [hs2] at this; exact this.trans hp
      have h3 : Did cf true nex s2 (runDirty rec e o s2).1 := by
        unfold runDirty; split
        · exact H.d (.runE .top e .dirty) i2 (fun _ => r2)
        · exact .refl _
      refine Did.andThen i2 h3 (fun o' s3 hs3 i3 _ => ?_)
      have r3 : s3.runs = [] := by
        have : (runDirty rec e o s2).1.runs = s2.runs := by
          unfold runDirty; split
          · exact R _ _ rfl
          · rfl
        rw [hs3] at this; exact this.trans r2
      exact H.did (.trav _) s3 i3 r3
    · exact h1.trans (H.did (.trav _) _ i1 hp)
  · exact .refl _
  · -- users
    rename_i e es
    have hp : st.runs = [] := hp
    split
    · exact H.did (.users es) st hi hp
    split
    · refine Did.andThen hi (H.d (.runE .top e .first) hi (fun _ => hp)) (fun o s hs i _ => H.did (.users es) s i ?_)
      have := R (.runE .top e .first) st rfl; rw [hs] at this; exact this.trans hp
    · refine Did.andThen hi (H.d (.check .top _) hi trivial) (fun o s2 hs2 i2 _ => ?_)
      have r2 : s2.runs = [] := by have := R (.check .top (st.effs e).deps) st rfl; rw [hs2] at this; exact this.trans hp
      have h3 : Did cf true nex s2 (runDirty rec e o s2).1 := by
        unfold runDirty; split
        · exact H.d (.runE .top e .dirty) i2 (fun _ => r2)
        · exact .refl _
      refine Did.andThen i2 h3 (fun o' s3 hs3 i3 _ => H.did (.users es) s3 i3 ?_)
      have : (runDirty rec e o s2).1.runs = s2.runs := by
        unfold runDirty; split
        · exact R _ _ rfl
        · rfl
      rw [hs3] at this; exact this.trans r2
  · exact .refl _
  · rename_i b x bs
    have hp : st.runs = [] := hp
    refine Did.andThen hi (H.d (.exec .top _) hi (.none rfl _)) (fun o s hs i _ => H.did (.handlers bs) s i ?_)
    have := R (.exec .top ((st.effs b).onerr x)) st rfl; rw [hs] at this; exact this.trans hp
  · -- round
    have hp : st.runs = [] := hp
    have h1 : Did cf true nex st (beginRound st) := .mic (.flow rfl (Ben.views _ _ _)) (fun _ _ => log_ne' rfl)
    have i1 := h1.steps.inv hi
    refine Did.andThen hi (h1.trans (H.did (.trav st.roots) _ i1 hp)) (fun o s2 hs2 i2 _ => ?_)
    have r2 : s2.runs = [] := by have := R (.trav st.roots) (beginRound st) rfl; rw [hs2] at this; exact this.trans hp
    refine Did.andThen i2 (H.did (.trav s2.all) s2 i2 r2) (fun o s3 hs3 i3 _ => ?_)
    have r3 : s3.runs = [] := by have := R (.trav s2.all) s2 rfl; rw [hs3] at this; exact this.trans r2
    have h4 : Did cf true nex s3 (endTrav s3) := .mic (.flow rfl (.refl _)) (fun _ _ => log_ne' rfl)
    exact h4.trans (H.did (.users _) _ (h4.steps.inv i3) r3)
  · -- flush
    have hp : st.runs = [] := hp
    have h1 : Did cf true nex st { st with tasks := [] } := .ben (Ben.views _ _ _)
    have i1 := h1.steps.inv hi
    refine Did.andThen hi (h1.trans (H.did (.handlers st.tasks) _ i1 hp)) (fun o s2 hs2 i2 _ => ?_)
    have r2 : s2.runs = [] := by have := R (.handlers st.tasks) { st with tasks := [] } rfl; rw [hs2] at this; exact this.trans hp
    refine Did.andThen i2 (H.did .round s2 i2 r2) (fun o s3 hs3 i3 _ => ?_)
    have r3 : s3.runs = [] := by have := R .round s2 rfl; rw [hs3] at this; exact this.trans r2
    split
    · exact .refl _
    · exact H.did .flush s3 i3 r3

theorem andThen_ok {r : Res V} {f : Out V → St V → Res V} {s : St V} {o : Out V} (h : andThen r f = (s, .ok o)) :
    ∃ s1 o1, r = (s1, .ok o1) ∧ f o1 s1 = (s, .ok o) := by
  obtain ⟨s1, x⟩ := r
  cases x with
  | error x => cases h
  | ok o1 => exact ⟨s1, o1, rfl, h⟩

/-- DestroyEffect that completes has destroyed the effect. -/
theorem destroy_dead (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (st s : St V) (o : Out V)
    (h : body cf rec (.destroy c e) st = (s, .ok o)) : (s.effs e).dead = true := by
  unfold body at h; dsimp only at h; split at h
  · cases h; assumption
  · obtain ⟨s1, _, _, h⟩ := andThen_ok h
    obtain ⟨s2, _, _, h⟩ := andThen_ok h
    obtain ⟨s3, _, _, h⟩ := andThen_ok h
    cases h; simp [markDead, St.setE, St.emit]

/-- **Every operation is a sequence of primitive changes, and every signal that it aborts has a cause.** -/
theorem go_did (cf : Cfg V) : ∀ (n : Nat), RecOk cf (go cf n)
  | 0 => ⟨fun _ _ _ _ => .refl _, go_runs cf 0, fun _ _ _ _ _ h => by cases h⟩
  | n + 1 => ⟨fun t _ hi hp => did_body (go_did cf n) t hi hp, go_runs cf (n + 1), destroy_dead (go cf n)⟩

end SvelteReactivity.Pkg07Reactivity05
