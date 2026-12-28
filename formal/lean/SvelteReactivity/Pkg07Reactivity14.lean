/-
  Annex D.1, package 07-reactivity-14: the effects of a root effect keep running after an exception.

  * req reactivity.effect.root-independent: `stays_open`, `keeps_running`, `change_runs`, `write_runs`,
    `root_effects_keep_running`, `root_effects_see_changes`, `open_of_unpaused`, `root_effects_settle`;
  * req reactivity.error.effect-no-boundary-ends-flush: `change_runs` for the effects that the ended flush left behind.

  Package 07-reactivity-13 has the same theorems for histories in which no exception ended an operation, and the theorems
  `root_kept` and `root_destroyed_only_if_asked` for all histories. Here `st` is any state between operations of any history
  (`Reach`), so also a state that an exception left: the creation of a root effect failed in the function of its creator, the
  creator was destroyed for it, another effect threw in the flush in which an effect of the root was scheduled, and so on.

  `dry = false` says that the machine did not run out of fuel. The operations after `st` in which an effect has to run are
  calm: no exception ended one of them (`lost` is the number of operations that an exception ended). An operation that an
  exception ends promises nothing for the effects that it did not reach until they are scheduled again (sec-flushbatch).

  Clause references: sec-reactivity-effects, sec-createeffect, sec-destroyeffect, sec-flushbatch, sec-processbatch,
  sec-markreactions, sec-internalset, sec-assignderived, sec-reactivity-invariants.
-/
import SvelteReactivity.Pkg07Reactivity14States
import SvelteReactivity.Pkg07Reactivity14Alone

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity14

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps VerStep)
open SvelteReactivity.XSim (VR)
open SvelteReactivity.Pkg07Reactivity13 hiding stays_open keeps_running write_runs root_effects_keep_running open_of_unpaused root_effects_settle

variable {V X R : Type}

section
variable [Inhabited V] [DecidableEq V] {g : G V X R}

theorem runs_dry (ops : List (Nat × Op V)) {st : TS V X R} (h : Reach g st) (hd : (runs g ops st).dry = false) : st.dry = false := by
  induction ops generalizing st with
  | nil => exact hd
  | cons o ops ih => exact (step_dry o.1 o.2 (reach_wf h).1 (ih (.step o.1 o.2 h) hd)).1

theorem runs_snoc (ops : List (Nat × Op V)) (n : Nat) (o : Op V) (st : TS V X R) : runs g (ops ++ [(n, o)]) st = step g n o (runs g ops st) := by
  unfold runs; rw [List.foldl_append]; rfl

/-- An effect that is not destroyed has no event `destroy`. -/
theorem live_no_destroy {st : TS V X R} (h : Reach g st) {y : Nat} {s : Shp} (hs : st.shp y = some s) (hd : s.dead = false) : Ev.destroy y ∉ st.ev := by
  obtain ⟨r, hr, rfl⟩ := shp_inv hs
  exact ((reach_jq h y).1 r hr hd).2.2.2

variable (hg : g.x.Acyclic)
include hg

/-! ### The states of any history -/

/-- The invariants hold in every state between operations, and an operation destroys and pauses nothing without a reason, also if an
  exception ends it. -/
theorem reach_pt {st : TS V X R} (h : Reach g st) : st.dry = false → Pt g False st ∧ Ih st := by
  induction h with
  | init vals =>
    letI : Keep V X := Keep.nil
    exact fun _ => ⟨Pt.of (init_qs vals), fun x s hs => by cases hs⟩
  | @step st n o h ih =>
    intro hd
    obtain ⟨w, hs, h0⟩ := reach_wf h
    obtain ⟨d0, d1⟩ := step_dry n o w hd
    obtain ⟨p, j⟩ := ih d0
    cases hx : (opGo g n o st).exc with
    | true =>
      obtain ⟨k, l⟩ := step_xp hg n o w p h0 hs hx d1
      exact ⟨k, l.ih j⟩
    | false =>
      letI : Keep V X := Keep.nil
      obtain ⟨k, l, _⟩ := step_calm hg n o w (p.qs False.elim (fun _ _ _ _ _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩)) hx
      exact ⟨Pt.of k, l.ih j⟩

/-- What happened to the life and the pauses of the effects during one operation. -/
theorem step_lf {st : TS V X R} (h : Reach g st) (n : Nat) (o : Op V) (hd : (step g n o st).dry = false) : Lf Non st (step g n o st) := by
  obtain ⟨w, hs, h0⟩ := reach_wf h
  obtain ⟨d0, d1⟩ := step_dry n o w hd
  have p := (reach_pt hg h d0).1
  cases hx : (opGo g n o st).exc with
  | true => exact (step_xp hg n o w p h0 hs hx d1).2
  | false =>
    letI : Keep V X := Keep.nil
    exact (step_calm hg n o w (p.qs False.elim (fun _ _ _ _ _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩)) hx).2.1

theorem runs_lf' (ops : List (Nat × Op V)) {st : TS V X R} (h : Reach g st) (hd : (runs g ops st).dry = false) : Lf Non st (runs g ops st) := by
  induction ops generalizing st with
  | nil => exact .refl st
  | cons o ops ih =>
    have h1 := Reach.step o.1 o.2 h
    have hd1 := runs_dry ops h1 hd
    exact (step_lf hg h o.1 o.2 hd1).trans (reach_pt hg h (step_dry o.1 o.2 (reach_wf h).1 hd1).1).1.tree.cl (ih h1 hd) (fun _ => id) (fun _ => id)

/-- A sequence of calm operations keeps the invariants for a choice of dependencies. -/
theorem runs_calm [Keep V X] (ops : List (Nat × Op V)) {st : TS V X R} (h : Reach g st) (q : Qs g st) (hc : (runs g ops st).lost = st.lost) : Qs g (runs g ops st) := by
  induction ops generalizing st with
  | nil => exact q
  | cons o ops ih =>
    have w := (reach_wf h).1
    obtain ⟨k1, k2⟩ := step_lost (g := g) o.1 o.2 w
    have h1 := Reach.step o.1 o.2 h
    have k3 := (runs_fate ops h1 0).1
    have hc : (runs g ops (step g o.1 o.2 st)).lost = st.lost := hc
    have hl : (step g o.1 o.2 st).lost = st.lost := Nat.le_antisymm (hc ▸ k3) k2
    exact ih h1 (step_calm hg o.1 o.2 w q (k1.mpr hl)).1 (hc.trans hl.symm)

/-! ### Nothing that happens to the creator reaches the effects of a root effect -/

/-- **What happens to the creator of a root effect does not reach the effects of the root effect, also if functions throw** (req
  reactivity.effect.root-independent). Let `x` be an effect of the root effect `c`, with none destroyed or paused between
  them. Whatever operations follow, with their events `l`, also operations that an exception ends: if user code does not ask
  for the destruction of `x`, `c` or an effect between them, does not pause one of them, and no effect above `x` up to `c`
  runs again, then `x` is neither destroyed nor paused, nor is any effect up to `c`. The condition does not mention the
  creator of `c`: it can run again, throw, be paused, or be destroyed. -/
theorem stays_open {st : TS V X R} (h : Reach g st) (ops : List (Nat × Op V)) (hdry : (runs g ops st).dry = false) {c x : Nat} (hc : Rt st.shp c) (hb : Below st.shp c x)
    (ho : Open st.shp x) {l : List (Ev V)} (hl : (runs g ops st).ev = st.ev ++ l)
    (hq : ∀ y, Below st.shp c y → Below st.shp y x → Ev.ask y ∉ l ∧ Ev.pause y ∉ l ∧ (y ≠ x → Ev.start y ∉ l)) : Open (runs g ops st).shp x := by
  have lf := runs_lf' hg ops h hdry
  have tr := (reach_pt hg h (runs_dry ops h hdry)).1.tree
  have hdes : ∀ y, (∃ s', (runs g ops st).shp y = some s' ∧ s'.dead = false) → Ev.destroy y ∉ l := by
    rintro y ⟨s', h1, h2⟩ hm
    exact live_no_destroy (runs_reach h ops) h1 h2 (by rw [hl]; exact List.mem_append_right _ hm)
  -- from the root effect down to `x`
  have key : ∀ y, Below st.shp c y → Below st.shp y x → Open st.shp y → Open (runs g ops st).shp y := by
    intro y hy
    induction hy with
    | refl =>
      intro hcx o
      obtain ⟨s, k1, k2⟩ := hc
      obtain ⟨r, hr, rfl⟩ := shp_inv k1
      obtain ⟨s2, m1, m2⟩ := o.live
      rw [k1] at m1; cases m1
      obtain ⟨⟨r', n1, n2, _⟩, _⟩ := root_kept h ops hr k2 m2 hl (hq c .refl hcx).1
      obtain ⟨s', n3, n4, _⟩ := lf.ki c _ k1
      rw [shp_some n1] at n3; cases n3
      exact .root (shp_some n1) n2 (n4.trans k2)
    | @sub y p s h1 h2 h3 h4 ih =>
      intro hyx o
      have hcy : Below st.shp c y := .sub h1 h2 h3 h4
      have hpx : Below st.shp p x := (Below.sub h1 h2 h3 .refl).trans hyx
      have op := ih hpx (o.up h1 h2 h3)
      have hne : p ≠ x := by have := tr.par h1 h3; have := below_le tr hyx; omega
      have hsp : Ev.start p ∉ l := (hq p h4 hpx).2.2 hne
      obtain ⟨s1, m1, m2⟩ := o.live
      rw [h1] at m1; cases m1
      have hi : s.inert = false := by
        cases o with
        | root k1 _ k3 => rw [h1] at k1; cases k1; exact absurd k3 h2
        | sub k1 _ _ k4 _ _ => rw [h1] at k1; cases k1; exact k4
      obtain ⟨s', n1, n2, n3⟩ := lf.ki y s h1
      have hd' : s'.dead = false := by
        cases hd : s'.dead with
        | false => rfl
        | true =>
          exfalso
          rcases lf.dd y s s' l h1 n1 hl h2 m2 hd with k | ⟨p', k1, k2⟩ | k
          · exact (hq y hcy hyx).1 k
          · rw [h3] at k1; cases k1
            exact k2.elim hsp (hdes p op.live)
          · exact k
      have hi' : s'.inert = false := by
        cases hd : s'.inert with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨e, k1, k2⟩ := lf.pa y s s' l h1 n1 hl h2 hi hd
          exact (hq e (below_linear hc hcy k2) (k2.trans hyx)).2.1 k1
      exact .sub n1 hd' (by rw [n2]; exact h2) hi' ((n3 h2).trans h3) op
  exact key x hb .refl ho

/-- **The pause of its creator does not pause a root effect, whenever it is created** (req
  reactivity.effect.root-independent), in any history. Let `x` be an effect of the root effect `c`. If no effect from `c` to `x`
  is destroyed, and none has ever been paused, `x` is open. -/
theorem open_of_unpaused {st : TS V X R} (h : Reach g st) (hdry : st.dry = false) {c x : Nat} (hc : Rt st.shp c) (hb : Below st.shp c x)
    (hq : ∀ y, Below st.shp c y → Below st.shp y x → Ev.pause y ∉ st.ev ∧ ∀ s, st.shp y = some s → s.dead = false) : Open st.shp x := by
  have key : ∀ y, Below st.shp c y → Below st.shp y x → Open st.shp y := by
    intro y hy
    induction hy with
    | refl => intro hx; obtain ⟨s, k1, k2⟩ := hc; exact .root k1 ((hq c .refl hx).2 s k1) k2
    | @sub y p s h1 h2 h3 h4 ih =>
      intro hyx
      have hcy : Below st.shp c y := .sub h1 h2 h3 h4
      refine .sub h1 ((hq y hcy hyx).2 s h1) h2 ?_ h3 (ih ((Below.sub h1 h2 h3 .refl).trans hyx))
      cases hi : s.inert with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, e, k1, k2⟩ := (reach_pt hg h hdry).2 y s h1 hi
        exact (hq e (below_linear hc hcy k2) (k2.trans hyx)).1 k1
  exact key x hb .refl

/-! ### They keep running -/

/-- After calm operations and a calm flush: a run of `x` has started, or `x` has the dependencies of its last run, and has seen
  what the choice says. -/
theorem after_flush [Keep V X] {st : TS V X R} (h : Reach g st) (q : Qs g st) {x : Nat} {rx : Ef V X} (hr : st.effs x = some rx) (hb : rx.k.br = false)
    (ops : List (Nat × Op V)) (n : Nat) (hcalm : (step g n .flush (runs g ops st)).lost = st.lost) (ho : Open (step g n .flush (runs g ops st)).shp x) :
    ∃ l, (step g n .flush (runs g ops st)).ev = st.ev ++ l ∧ (Ev.start x ∈ l ∨
      ∃ r', (step g n .flush (runs g ops st)).effs x = some r' ∧ r'.deps = rx.deps ∧ Seen (step g n .flush (runs g ops st)).d x r') := by
  have hs := runs_reach h ops
  obtain ⟨_, ⟨l, hl⟩, hf⟩ := (runs_fate ops h x).trans (step_fate hs n .flush x)
  refine ⟨l, hl, ?_⟩
  rcases hf l hl rx hr with ⟨_, _, k⟩ | ⟨r', k1, k2, _, _⟩
  · exact .inl (k.resolve_right (fun k => by rw [hcalm] at k; exact Nat.lt_irrefl _ k))
  · have w := (reach_wf hs).1
    obtain ⟨j1, j2⟩ := step_lost (g := g) n .flush w
    have hc1 : (runs g ops st).lost = st.lost := Nat.le_antisymm (hcalm ▸ j2) (runs_fate ops h x).1
    obtain ⟨q2, _, hcur, _⟩ := step_calm hg n .flush w (runs_calm hg ops h q hc1) (j1.mpr (hcalm.trans hc1.symm))
    exact .inr ⟨r', k1, k2.2.2.1, (settled q2 (reach_wf (.step n .flush hs)).2.1 (hcur rfl) k1 (by rw [k2.1]; exact hb) ho).2.2⟩

/-- `d` has the value that the run which recorded it saw, and it is up to date (sec-isdirty). -/
def Seen1 (st : TS V X R) (d : Dep (Except X V)) : Prop := CleanDeps st.d [d] ∧ st.d.cur d.sig = d.val

/-- **No change is lost, also after an exception** (req reactivity.effect.root-independent). Let `st` be any state between
  operations, for example one that an exception left, and `x` an effect that is neither a branch nor a root effect; `d` is a
  signal that the last run of `x` read and that is up to date in `st`. After any operations and a flush that no exception
  ended, if `x` is neither destroyed nor paused up to its root effect, then a run of `x` has started since, or `d` still has
  the version and the value that the last run saw. -/
theorem keeps_running {st : TS V X R} (h : Reach g st) {x : Nat} {rx : Ef V X} (hr : st.effs x = some rx) (hb : rx.k.br = false) (ops : List (Nat × Op V)) (n : Nat)
    (hdry : (step g n .flush (runs g ops st)).dry = false) (hcalm : (step g n .flush (runs g ops st)).lost = st.lost) (ho : Open (step g n .flush (runs g ops st)).shp x) :
    ∃ l, (step g n .flush (runs g ops st)).ev = st.ev ++ l ∧ (Ev.start x ∈ l ∨ ∀ d ∈ rx.deps, CleanDeps st.d [d] → Seen1 (step g n .flush (runs g ops st)) d) := by
  have hs := runs_reach h ops
  have p := (reach_pt hg h (runs_dry ops h (step_dry n .flush (reach_wf hs).1 hdry).1)).1
  obtain ⟨⟨l, hl⟩, _⟩ := ((runs_fate ops h x).trans (step_fate hs n .flush x)).2
  refine ⟨l, hl, Classical.byContradiction (fun hn => ?_)⟩
  simp only [not_or, Classical.not_forall] at hn
  obtain ⟨hn, d, hd, hc, hn2⟩ := hn
  letI : Keep V X := oneK x [d]
  have q : Qs g st := p.qs False.elim (fun y r h1 _ _ => by
    show CleanDeps st.d (if y = x then [d] else []) ∧ ∀ dp ∈ (if y = x then [d] else []), dp ∈ r.deps
    split
    · rename_i hy; subst hy; rw [hr] at h1; cases h1
      exact ⟨hc, fun dp h => by rw [List.mem_singleton.mp h]; exact hd⟩
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩)
  obtain ⟨l', h1, h2⟩ := after_flush hg h q hr hb ops n hcalm ho
  have : l' = l := List.append_cancel_left (h1.symm.trans hl)
  subst this
  obtain ⟨r', k1, k2, k3⟩ := h2.resolve_left hn
  have hc' : CleanDeps (step g n .flush (runs g ops st)).d [d] := by
    rcases k3 with k | ⟨_, k, _⟩ | k
    · exact fun dp h => by rw [List.mem_singleton.mp h]; exact k d (by rw [k2]; exact hd)
    · have k : CleanDeps _ (if x = x then [d] else []) := k
      rw [ite_eq_left rfl] at k; exact k
    · exact k.elim
  exact hn2 ⟨hc', ((reach_vi hg (.step n .flush hs)).2.1 x r' k1 d (by rw [k2]; exact hd)).2 (hc' d (by simp)).1⟩

omit hg in
/-- The operation `o` in the state `st` changes the signal `s`: a write to a source with another value (sec-internalset), or an
  assignment to a derived that changes its value (sec-assignderived). -/
def Changes (g : G V X R) (o : Op V) (st : TS V X R) (s : Sig) : Prop :=
  match o with
  | .set i v => s = .src i ∧ g.x.srcEquals i v (st.d.sval i) = false
  | .assign j v => s = .der j ∧ (XM.assignStep g.x (XM.upd g.x j st.d) j v).dver j ≠ (XM.upd g.x j st.d).dver j
  | _ => False

/-- MarkReactions (sec-markreactions) reaches every effect whose last run read a signal that depends on the changed one: the effect
  is then scheduled, whatever status an exception left it. The version of the changed signal is new. -/
theorem change_marks {st : TS V X R} (h : Reach g st) (hd : st.dry = false) {n : Nat} {o : Op V} {s : Sig} (hs : Changes g o st s) {x : Nat} {rx : Ef V X}
    (hr : st.effs x = some rx) (hdd : rx.dead = false) (hm : ∃ d ∈ rx.deps, XM.reachB (step g n o st).d s d.sig = true) :
    (step g n o st).lost = st.lost ∧ (step g n o st).dry = false ∧ st.d.wv < (step g n o st).d.curVer s ∧
      ∃ r1, (step g n o st).effs x = some r1 ∧ r1.deps = rx.deps ∧ r1.k = rx.k ∧ (r1.st ≠ .clean ∨ InU (step g n o st) x) := by
  obtain ⟨w, hstk, h0⟩ := reach_wf h
  have p := (reach_pt hg h hd).1
  have key : ∀ (d2 : DS V X R) (S : TS V X R), S.effs = st.effs → S.next = st.next → S.d = d2 → S.stk = st.stk → S.exc = st.exc → S.lost = st.lost → S.dry = st.dry →
      opGo g n o st = addW s (markAll s S) → st.d.wv < d2.curVer s →
      (step g n o st).lost = st.lost ∧ (step g n o st).dry = false ∧ st.d.wv < (step g n o st).d.curVer s ∧
        ∃ r1, (step g n o st).effs x = some r1 ∧ r1.deps = rx.deps ∧ r1.k = rx.k ∧ (r1.st ≠ .clean ∨ InU (step g n o st) x) := by
    intro d2 S e1 e2 e3 e4 e5 e6 e7 he hv
    have hbd : ∀ y r, S.effs y = some r → r.k.br = true → r.deps = [] := by rw [e1]; exact p.dp.bd
    letI : Keep V X := Keep.nil
    obtain ⟨u2, m2⟩ := markAll_up (T := Non) s S hbd
    have u3 := addW_up s (markAll s S) Non
    have hu := u2.trans u3
    have hx : (opGo g n o st).exc = false := by
      rw [he, addW_exc]; exact (foldl_exc (fun st (p : Nat × St) => markOne p.1 p.2 st) (fun st p => markOne_exc p.1 p.2 st) _ S).trans (e5.trans h0)
    have hD : (addW s (markAll s S)).d = d2 := by
      rw [addW_d]; unfold markAll; rw [foldl_d _ (fun st p => markOne_d _ _ st)]; exact e3
    have hstep : step g n o st = { addW s (markAll s S) with count := 0 } := by
      rw [← he]; exact (settle_eq _).2.2.2.2.2.1 hx
    have gd := opGo_good (g := g) n o w
    have hl := (step_lost (g := g) n o w).1.mp hx
    have hdr : (step g n o st).dry = false := by
      cases k : (step g n o st).dry with
      | false => rfl
      | true =>
        rw [hstep, ← he] at k
        rcases gd.fuel k with k | k
        · rw [hd] at k; cases k
        · rw [hx] at k; cases k
    refine ⟨hl, hdr, ?_⟩
    rw [hstep] at hm ⊢
    generalize addW s (markAll s S) = b at hu hD u3 hm ⊢
    refine ⟨by show _ < b.d.curVer s; rw [hD]; exact hv, ?_⟩
    obtain ⟨r1, k1, k2, _⟩ := hu.rec' x rx (by rw [e1]; exact hr)
    obtain ⟨q, k3, _, _, _, k4⟩ := hu.back k1
    rw [e1, hr] at k3; cases k3
    refine ⟨r1, k1, k2, congrArg Shp.k k4, ?_⟩
    obtain ⟨d, d1, d3⟩ := hm
    have hm : (x, if rx.deps.any (fun dp => decide (dp.sig = s)) then St.dirty else St.maybe) ∈ affected S s := by
      unfold affected
      refine List.mem_filterMap.mpr ⟨x, List.mem_range.mpr (e2 ▸ w.lt x rx hr), ?_⟩
      rw [e1, hr]; dsimp only
      have : (!rx.dead && rx.deps.any (fun dp => XM.reachB S.d s dp.sig)) = true := by
        rw [hdd, e3, ← hD]
        simp only [Bool.not_false, Bool.true_and, List.any_eq_true]
        exact ⟨d, d1, d3⟩
      rw [this]; rfl
    rcases u3.mkd (m2 _ hm) with k | k | k
    · have : stkE b = stkE st := hu.sh.stkE.trans (by unfold stkE; rw [e4])
      rw [this] at k; exact absurd k (stkE_nil hstk x)
    · obtain ⟨q, q1, q2⟩ := k
      rw [k1] at q1; cases q1; exact .inl q2
    · exact .inr k
  have ens : ∀ (a : TS V X R) (d : DS V X R), ({ ensure a with d := d } : TS V X R).effs = a.effs ∧ (ensure a).next = a.next ∧ (ensure a).stk = a.stk ∧ (ensure a).exc = a.exc ∧
      (ensure a).lost = a.lost ∧ (ensure a).dry = a.dry := fun a d => by unfold ensure; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases o with
  | set i v =>
    obtain ⟨rfl, hne⟩ := hs
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ens st (XM.setS g.x i v st.d)
    refine key (XM.setS g.x i v st.d) { ensure st with d := XM.setS g.x i v st.d } a1 a2 rfl a3 a4 a5 a6 ?_ ?_
    · show wr g i v st = _
      unfold wr; rw [hne]; rfl
    · show _ < (XM.setS g.x i v st.d).sver i
      have : (XM.setS g.x i v st.d).sver i = st.d.wv + 1 := by unfold XM.setS; rw [hne]; simp [fset]
      omega
  | assign j v =>
    obtain ⟨rfl, hne⟩ := hs
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ens { st with d := XM.upd g.x j st.d } (XM.assignStep g.x (XM.upd g.x j st.d) j v)
    refine key (XM.assignStep g.x (XM.upd g.x j st.d) j v) { ensure { st with d := XM.upd g.x j st.d } with d := XM.assignStep g.x (XM.upd g.x j st.d) j v } a1 a2 rfl a3 a4 a5 a6 ?_ ?_
    · show asg g j v st = _
      unfold asg; dsimp only; rw [ite_eq_right hne]
    · show _ < (XM.assignStep g.x (XM.upd g.x j st.d) j v).dver j
      have hw : st.d.wv ≤ (XM.upd g.x j st.d).wv := (XSim.get_vs g.mg hg p.dr (.der j)).wv
      rcases XM.assignStep_cases g.mg hg (XM.upd g.x j st.d) j v with e | e
      · have e : XM.assignStep g.x (XM.upd g.x j st.d) j v = XM.upd g.x j st.d := e
        rw [e] at hne; exact absurd rfl hne
      · have e : XM.assignStep g.x (XM.upd g.x j st.d) j v = XM.ovr (XM.upd g.x j st.d) j v := e
        rw [e]; simp only [XM.ovr, fset, ↓reduceIte]; omega
  | _ => exact hs.elim

/-- **An effect that an exception left behind runs when it is scheduled again** (req reactivity.effect.root-independent, req
  reactivity.error.effect-no-boundary-ends-flush). Let `st` be any state between operations, also one in which `x` missed
  changes because an exception ended the flush that would have run it. A write or an assignment `o` changes the signal `s`,
  and the last run of `x` read `s` or a derived that depends on `s`. After any further operations and a flush, with no
  exception since `st`, if `x` is neither destroyed nor paused up to its root effect, then a run of `x` has started, or
  every signal that the last run of `x` read is up to date and has the value that the run saw: `x` missed nothing, neither
  this change nor one before the exception. -/
theorem change_runs {st : TS V X R} (h : Reach g st) {m : Nat} {o : Op V} {s : Sig} (hs : Changes g o st s) {x : Nat} {rx : Ef V X} (hr : st.effs x = some rx) (hb : rx.k.br = false)
    (hd : rx.dead = false) (hm : ∃ d ∈ rx.deps, XM.reachB (step g m o st).d s d.sig = true) (ops : List (Nat × Op V)) (n : Nat)
    (hdry : (step g n .flush (runs g ops (step g m o st))).dry = false) (hcalm : (step g n .flush (runs g ops (step g m o st))).lost = st.lost)
    (ho : Open (step g n .flush (runs g ops (step g m o st))).shp x) :
    ∃ l, (step g n .flush (runs g ops (step g m o st))).ev = st.ev ++ l ∧ (Ev.start x ∈ l ∨ ∀ d ∈ rx.deps, Seen1 (step g n .flush (runs g ops (step g m o st))) d) := by
  have h1 := Reach.step m o h
  have hs' := runs_reach h1 ops
  have hd1 := runs_dry ops h1 (step_dry n .flush (reach_wf hs').1 hdry).1
  obtain ⟨c1, _, _, r1, k1, k2, k3, k4⟩ := change_marks hg h (step_dry m o (reach_wf h).1 hd1).1 (n := m) hs hr hd hm
  have p := (reach_pt hg h1 hd1).1
  letI : Keep V X := oneK x rx.deps
  have q : Qs g (step g m o st) := p.qs False.elim (fun y r e1 e2 e3 => by
    show CleanDeps _ (if y = x then rx.deps else []) ∧ ∀ dp ∈ (if y = x then rx.deps else []), dp ∈ r.deps
    split
    · rename_i hy; subst hy; rw [k1] at e1; cases e1
      exact (k4.elim (fun k => k e2) e3).elim
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩)
  obtain ⟨l, e1, e2⟩ := after_flush hg h1 q k1 (by rw [k3]; exact hb) ops n (hcalm.trans c1.symm) ho
  obtain ⟨⟨l0, hl0⟩, _⟩ := (step_fate h m o x).2
  refine ⟨l0 ++ l, by rw [e1, hl0, List.append_assoc], ?_⟩
  rcases e2 with e2 | ⟨r', e2, e3, e4⟩
  · exact .inl (List.mem_append_right _ e2)
  · refine .inr (fun d hd => ?_)
    have hc : CleanDeps (step g n .flush (runs g ops (step g m o st))).d rx.deps := by
      rcases e4 with k | ⟨_, k, _⟩ | k
      · rw [← k2, ← e3]; exact k
      · have k : CleanDeps _ (if x = x then rx.deps else []) := k
        rw [ite_eq_left rfl] at k; exact k
      · exact k.elim
    exact ⟨fun dp h => by rw [List.mem_singleton.mp h]; exact hc d hd, ((reach_vi hg (.step n .flush hs')).2.1 x r' e2 d (by rw [e3, k2]; exact hd)).2 (hc d hd).1⟩

/-- **A change of a signal that the last run of an effect read runs the effect**, also after an exception (req
  reactivity.effect.root-independent): as `change_runs`, for a signal that the run itself read. -/
theorem write_runs {st : TS V X R} (h : Reach g st) {m : Nat} {o : Op V} {s : Sig} (hs : Changes g o st s) {x : Nat} {rx : Ef V X} (hr : st.effs x = some rx) (hb : rx.k.br = false)
    (hd : rx.dead = false) (hm : ∃ d ∈ rx.deps, d.sig = s) (ops : List (Nat × Op V)) (n : Nat)
    (hdry : (step g n .flush (runs g ops (step g m o st))).dry = false) (hcalm : (step g n .flush (runs g ops (step g m o st))).lost = st.lost)
    (ho : Open (step g n .flush (runs g ops (step g m o st))).shp x) :
    ∃ l, (step g n .flush (runs g ops (step g m o st))).ev = st.ev ++ l ∧ Ev.start x ∈ l := by
  obtain ⟨d, d1, d2⟩ := hm
  have hre : XM.reachB (step g m o st).d s d.sig = true := by
    rw [d2]; cases s <;> rw [XM.reachB] <;> simp
  obtain ⟨l, h1, h2⟩ := change_runs hg h hs hr hb hd ⟨d, d1, hre⟩ ops n hdry hcalm ho
  refine ⟨l, h1, h2.resolve_right (fun k => ?_)⟩
  have hr1 := Reach.step m o h
  have hs' := runs_reach hr1 ops
  have hd1 := runs_dry ops hr1 (step_dry n .flush (reach_wf hs').1 hdry).1
  obtain ⟨_, _, hv, _⟩ := change_marks hg h (step_dry m o (reach_wf h).1 hd1).1 (n := m) hs hr hd ⟨d, d1, hre⟩
  have v0 := reach_vi hg h
  have v1 := step_vs' hg m o st v0
  have v2 := ((runs_vs hg ops (step g m o st)).trans (step_vs' hg n .flush _)) v1.1
  have hle := (v0.2.1 x rx hr d d1).1
  have hc : (step g n .flush (runs g ops (step g m o st))).d.curVer d.sig = d.ver := ((k d d1).1 d (by simp)).1
  rw [d2] at hc
  by_cases e : (step g n .flush (runs g ops (step g m o st))).d.curVer s = (step g m o st).d.curVer s
  · omega
  · have := v2.2.verFresh s e
    have := v1.2.wv
    omega

/-! ### Together -/

/-- **The effects of a root effect keep running, whatever happens to the creator of the root effect, also after exceptions** (req
  reactivity.effect.root-independent): `stays_open` and `keeps_running` together. `c` is a root effect and `x` an effect of
  it that is open in the state `st`, which an exception can have left; the events `l` of the operations `ops` and of a flush
  hold no request to destroy or to pause an effect from `c` to `x` and no new run of an effect between them. Then `x` is
  still open, and it ran again or no signal that it read, and that was up to date in `st`, has changed. -/
theorem root_effects_keep_running {st : TS V X R} (h : Reach g st) {c x : Nat} (hc : Rt st.shp c) (hbl : Below st.shp c x) (ho : Open st.shp x) {rx : Ef V X} (hr : st.effs x = some rx)
    (hb : rx.k.br = false) (ops : List (Nat × Op V)) (n : Nat) (hdry : (step g n .flush (runs g ops st)).dry = false) (hcalm : (step g n .flush (runs g ops st)).lost = st.lost)
    {l : List (Ev V)} (hl : (step g n .flush (runs g ops st)).ev = st.ev ++ l)
    (hq : ∀ y, Below st.shp c y → Below st.shp y x → Ev.ask y ∉ l ∧ Ev.pause y ∉ l ∧ (y ≠ x → Ev.start y ∉ l)) :
    Open (step g n .flush (runs g ops st)).shp x ∧ (Ev.start x ∈ l ∨ ∀ d ∈ rx.deps, CleanDeps st.d [d] → Seen1 (step g n .flush (runs g ops st)) d) := by
  have o := stays_open hg h (ops ++ [(n, .flush)]) (by rw [runs_snoc]; exact hdry) hc hbl ho (by rw [runs_snoc]; exact hl) hq
  rw [runs_snoc] at o
  obtain ⟨m, h1, h2⟩ := keeps_running hg h hr hb ops n hdry hcalm o
  have : m = l := List.append_cancel_left (h1.symm.trans hl)
  subst this
  exact ⟨o, h2⟩

/-- **After an exception, the effects of a root effect run for later changes** (req reactivity.effect.root-independent):
  `stays_open` and `write_runs` together. `c` is a root effect, created by an effect or by a derived or from outside, and `x`
  an effect of it that is open in the state `st`, which an exception can have left. A write or an assignment `o` changes a
  signal that the last run of `x` read. After any further operations `ops`, which can run, pause or destroy the creator
  of `c`, and a flush, with no exception since `st`: `x` is open and ran again. -/
theorem root_effects_see_changes {st : TS V X R} (h : Reach g st) {c x : Nat} (hc : Rt st.shp c) (hbl : Below st.shp c x) (ho : Open st.shp x) {rx : Ef V X} (hr : st.effs x = some rx)
    (hb : rx.k.br = false) {m : Nat} {o : Op V} {s : Sig} (hs : Changes g o st s) (hm : ∃ d ∈ rx.deps, d.sig = s) (ops : List (Nat × Op V)) (n : Nat)
    (hdry : (step g n .flush (runs g ops (step g m o st))).dry = false) (hcalm : (step g n .flush (runs g ops (step g m o st))).lost = st.lost)
    {l : List (Ev V)} (hl : (step g n .flush (runs g ops (step g m o st))).ev = st.ev ++ l)
    (hq : ∀ y, Below st.shp c y → Below st.shp y x → Ev.ask y ∉ l ∧ Ev.pause y ∉ l ∧ (y ≠ x → Ev.start y ∉ l)) :
    Open (step g n .flush (runs g ops (step g m o st))).shp x ∧ Ev.start x ∈ l := by
  have e : runs g (((m, o) :: ops) ++ [(n, .flush)]) st = step g n .flush (runs g ops (step g m o st)) := runs_snoc _ _ _ _
  have op := stays_open hg h (((m, o) :: ops) ++ [(n, .flush)]) (by rw [e]; exact hdry) hc hbl ho (by rw [e]; exact hl) hq
  rw [e] at op
  have hd : rx.dead = false := by
    letI : Keep V X := Keep.nil
    obtain ⟨r, k1, k2, _⟩ := eff_open ho
    rw [hr] at k1; cases k1; exact k2
  obtain ⟨l', h1, h2⟩ := write_runs hg h hs hr hb hd hm ops n hdry hcalm op
  have : l' = l := List.append_cancel_left (h1.symm.trans hl)
  subst this
  exact ⟨op, h2⟩

omit hg in
/-- **The teardown of an effect is called only because the effect runs again or is destroyed**, also if exceptions ended operations
  (req reactivity.effect.root-independent). If no run of `x` started after `st` and `x` is not destroyed in the end, `x` still
  has the teardown and the dependencies of its last run, and there is no event of it: its teardown was not called. -/
theorem left_alone {st : TS V X R} (h : Reach g st) (ops : List (Nat × Op V)) (hdry : (runs g ops st).dry = false) {x : Nat} {rx : Ef V X} (hr : st.effs x = some rx)
    {l : List (Ev V)} (hl : (runs g ops st).ev = st.ev ++ l) (hd : ∀ r', (runs g ops st).effs x = some r' → r'.dead = false) (hs : Ev.start x ∉ l) :
    (∃ r', (runs g ops st).effs x = some r' ∧ r'.dead = false ∧ r'.td = rx.td ∧ r'.deps = rx.deps ∧ r'.runs = rx.runs) ∧ Ev.teardown x ∉ l ∧ Ev.destroy x ∉ l := by
  rcases runs_fd ops h x with k | k
  · rw [hdry] at k; cases k
  · obtain ⟨_, r', k1, k2, k3, k4⟩ := (k l hl (stkE_nil (reach_wf h).2.1 x) rx hr).resolve_left hs
    have k5 := hd r' k1
    obtain ⟨_, k6, k7⟩ := k4.resolve_right (by rw [k5]; simp)
    have no : ∀ y, about x y = true → y ∉ l := fun y hy hm => by
      have : y ∈ l.filter (about x) := List.mem_filter.mpr ⟨hm, hy⟩
      rw [k7] at this; cases this
    exact ⟨⟨r', k1, k5, k6, k2, k3⟩, no _ (by simp [about]), no _ (by simp [about])⟩

/-- **The teardowns of the effects of a root effect are not called for anything that happens to its creator** (req
  reactivity.effect.root-independent), also if functions throw. `c` is a root effect and `x` an effect of it, open in `st`; the
  events `l` of the operations `ops` hold no request to destroy or to pause an effect from `c` to `x` and no new run of an
  effect between them, as for `stays_open`. Then `x` ran again because of its own dependencies, or its teardown was not
  called and `x` still has it. -/
theorem root_effects_keep_teardown {st : TS V X R} (h : Reach g st) (ops : List (Nat × Op V)) (hdry : (runs g ops st).dry = false) {c x : Nat} (hc : Rt st.shp c) (hbl : Below st.shp c x)
    (ho : Open st.shp x) {rx : Ef V X} (hr : st.effs x = some rx) {l : List (Ev V)} (hl : (runs g ops st).ev = st.ev ++ l)
    (hq : ∀ y, Below st.shp c y → Below st.shp y x → Ev.ask y ∉ l ∧ Ev.pause y ∉ l ∧ (y ≠ x → Ev.start y ∉ l)) :
    Ev.destroy x ∉ l ∧ (Ev.start x ∈ l ∨ (Ev.teardown x ∉ l ∧ ∃ r', (runs g ops st).effs x = some r' ∧ r'.dead = false ∧ r'.td = rx.td)) := by
  have op := stays_open hg h ops hdry hc hbl ho hl hq
  have hd : ∀ r', (runs g ops st).effs x = some r' → r'.dead = false := by
    letI : Keep V X := Keep.nil
    obtain ⟨r, k1, k2, _⟩ := eff_open op
    intro r' h'; rw [k1] at h'; cases h'; exact k2
  refine ⟨fun hm => ?_, Classical.byContradiction (fun hn => ?_)⟩
  · letI : Keep V X := Keep.nil
    obtain ⟨r, k1, k2, _⟩ := eff_open op
    exact live_no_destroy (runs_reach h ops) (shp_some k1) k2 (by rw [hl]; exact List.mem_append_right _ hm)
  · rw [not_or] at hn
    obtain ⟨⟨r', k1, k2, k3, _⟩, k4, _⟩ := left_alone h ops hdry hr hl hd hn.1
    exact hn.2 ⟨k4, r', k1, k2, k3⟩

/-- **Every effect of a root effect settles** (req reactivity.effect.root-independent). After any flush that no exception ended, in
  any history, let `c` be a root effect and `x` an effect of it, neither a branch nor a root effect; no effect from `c` to `x`
  is destroyed, and none has ever been paused. Then nothing is scheduled for `x`, and either `x` has run and every signal that
  its last run read is up to date and has the value that the run saw, or an exception ended an earlier
  operation and `x` has not been checked or run since (`left`, which says nothing about the values that `x` read); the next change
  of a signal that it read runs it (`change_runs`). -/
theorem root_effects_settle {st : TS V X R} (h : Reach g st) (n : Nat) (hdry : (step g n .flush st).dry = false) (hcalm : (step g n .flush st).lost = st.lost) {c x : Nat} {r : Ef V X}
    (hc : Rt (step g n .flush st).shp c) (hb : Below (step g n .flush st).shp c x) (hr : (step g n .flush st).effs x = some r) (hk : r.k.br = false)
    (hq : ∀ y, Below (step g n .flush st).shp c y → Below (step g n .flush st).shp y x →
      Ev.pause y ∉ (step g n .flush st).ev ∧ ∀ s, (step g n .flush st).shp y = some s → s.dead = false) :
    r.st = .clean ∧ ((r.ran = true ∧ ∀ d ∈ r.deps, Seen1 (step g n .flush st) d) ∨ (r.left.isSome = true ∧ 0 < (step g n .flush st).lost)) := by
  have hr1 := Reach.step n .flush h
  have o := open_of_unpaused hg hr1 hdry hc hb hq
  have w := (reach_wf h).1
  letI : Keep V X := Keep.nil
  have q : Qs g st := (reach_pt hg h (step_dry n .flush w hdry).1).1.qs False.elim (fun _ _ _ _ _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩)
  obtain ⟨q2, _, hcur, _⟩ := step_calm hg n .flush w q ((step_lost (g := g) n .flush w).1.mpr hcalm)
  obtain ⟨h1, h2, h3⟩ := settled q2 (reach_wf hr1).2.1 (hcur rfl) hr hk o
  refine ⟨h1, ?_⟩
  cases hl : r.left with
  | some s =>
    refine .inr ⟨rfl, Nat.pos_of_ne_zero (fun h0 => ?_)⟩
    have := (reach_wf hr1).1.lf h0 x r hr
    rw [hl] at this; cases this
  | none =>
    refine .inl ⟨h2.resolve_right (by unfold Ef.status; rw [h1, hl]; simp), fun d hd => ?_⟩
    have hc' : CleanDeps (step g n .flush st).d r.deps := by
      rcases h3 with k | ⟨k, _⟩ | k
      · exact k
      · rw [hl] at k; cases k
      · exact k.elim
    exact ⟨fun dp h => by rw [List.mem_singleton.mp h]; exact hc' d hd, ((reach_vi hg hr1).2.1 x r hr d hd).2 (hc' d hd).1⟩

end

end SvelteReactivity.Pkg07Reactivity14
