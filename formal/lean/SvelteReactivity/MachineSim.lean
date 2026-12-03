/-
  Annex D.1, the effects of the extended machine and of the base machine at the end of each flush
  (sec-annex-d-lean-machine-sim).

  The extended machine (`MachineEffects.lean`) and the base machine (`Lifecycle.lean`) were
  connected only through their deriveds (`get_agree_base`). This file connects their effects. A
  graph of the base machine whose effects are top-level effects that only read signals and return no
  teardown (`BFrag`) is translated to a program of the extended machine (`ofBaseM`): each effect of
  the base machine is a template of the extended machine, created from outside any reaction in the
  order of the numbering (`mount`). The two machines run the same operations from outside any
  reaction (`JReach`): Set, Get, `flushSync()`, the creation of the effects and their destruction.
  The two machines schedule and order effects differently: the base machine has statuses, tree order
  and the separation of user effects (sec-processbatch), the extended machine the order of
  scheduling. The theorem `sim_flush` relates the two machines at the end of each flush only (it is
  not a step-by-step simulation: each side is proved equal to the same denotation, `trueVal` and
  `Eff.pre`): after every `flushSync()` that completes in both machines, the same effects are live,
  and the last run of each live effect read the same signals with the same values in both
  machines. On the fragment (flat, read-only, no teardowns, no root or branch effects) statuses,
  tree order and the separation of user effects cannot change what an effect observes, so the
  theorem shows that the two machines agree where their differences cannot matter, not that the
  differences are harmless in general. `MachineSimRuns.lean` relates the runs of a flush.
  `MachineSimExamples.lean` runs both machines on a program with conditional reads.

  Clause references: sec-flush, sec-flushbatch, sec-processbatch, sec-runeffect, sec-updatereaction,
  sec-commitdependencies, sec-createeffect, sec-destroyeffect, sec-set, sec-get,
  sec-reactivity-invariant-no-lost-updates.
-/
import SvelteReactivity.MachineSimExt
import SvelteReactivity.MachineSimBase
import SvelteReactivity.MachineBase

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XSim

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V]

/-! ### The translation -/

/-- A function of an effect of the base machine as a function of the extended machine: reads
  continue with the value read; the error branch does not arise, since no derived of a graph of the
  base machine throws (`liftP`). (sec-createeffect, sec-get) -/
def liftE : Eff V → EP V X
  | .done => .done none
  | .read s k => .read s (fun r => match r with
    | .ok v => liftE (k v)
    | .error _ => .done none)
  | _ => .throw

/-- A graph of the base machine as a program of the extended machine: the deriveds are `ofBase`,
  effect `e` is the template `e`, a user effect stays a user effect and every other kind runs when
  it is created (sec-createeffect, step 5); IsStrictlyEqual, the stale reaction error, the test
  `instanceof Error` and the round limit are parameters. The fragment (`BFrag`) has no root or
  branch effect, so no effect of the extended machine is a `root` effect. -/
def ofBaseM (bg : Graph V) (se : V → V → Bool) (stale : R) (ie : R → Bool) (limit : Nat) : MG V X R :=
  { x := ofBase bg se stale ie, kind := fun t => if bg.kind t = .user then .user else .sync,
    prog := fun t => liftE (bg.eff t), limit := limit }

theorem liftE_ro : ∀ (p : Eff V), BRO p → RO (liftE p : EP V X)
  | .done, _ => rfl
  | .read _ k, h => by
    simp only [liftE, RO]
    intro r
    cases r with
    | ok v => exact liftE_ro (k v) (h v)
    | error _ => rfl
  | .write _ _ _, h => absurd h id
  | .readU _ _, h => absurd h id
  | .throw, h => absurd h id

theorem ofBaseM_frag {bg : Graph V} (hF : BFrag bg) (se : V → V → Bool) (stale : R) (ie : R → Bool) (limit : Nat) :
    Frag (ofBaseM bg se stale ie limit : MG V X R) := by
  refine ⟨rfl, fun t => liftE_ro _ (hF.ro t), fun t => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  simp only [ofBaseM]
  split <;> simp

/-- The replay of a translated function, answered by values, is the replay of the base function
  (`Eff.pre`). -/
theorem treadsE_lift (ρ : Sig → V) : ∀ (p : Eff V), BRO p →
    treadsE (fun s => (.ok (ρ s) : Except X V)) (liftE p) = p.pre ρ
  | .done, _ => rfl
  | .read s k, h => by
    simp only [liftE, treadsE, Eff.pre]
    rw [treadsE_lift ρ (k (ρ s)) (h _)]
  | .write _ _ _, h => absurd h id
  | .readU _ _, h => absurd h id
  | .throw, h => absurd h id

theorem reachesWrite_ro (ρ : Sig → V) : ∀ (p : Eff V), BRO p → p.reachesWrite ρ = false
  | .done, _ => rfl
  | .read s k, h => by simp only [Eff.reachesWrite]; exact reachesWrite_ro ρ (k (ρ s)) (h _)
  | .write _ _ _, h => absurd h id
  | .readU _ _, h => absurd h id
  | .throw, h => absurd h id

/-- The meaning of a signal depends only on the values of the sources. -/
theorem trueVal_val (bg : Graph V) {a b : Src V} (hab : a.val = b.val) (s : Sig) : trueVal bg a s = trueVal bg b s := by
  have hd : ∀ j, trueDer bg a j = trueDer bg b j := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      rw [trueDer, trueDer]
      congr 1
      funext s
      cases s with
      | src i => simp [hab]
      | der m =>
        by_cases h : m < j
        · simp [h, ih m h]
        · simp [h]
  cases s with
  | src i => simp [trueVal, hab]
  | der j => exact hd j

/-! ### The two machines side by side -/

section
variable (bg : Graph V) (se : V → V → Bool) (stale : R) (ie : R → Bool) (limit : Nat)

/-- The pairs of states that the two machines reach by the same operations from outside any
  reaction, each returning normally in both: the initial states; the creation of the next effect of
  the numbering (in the base machine the top-level effects exist from the start, `init`); Set; Get;
  `flushSync()`; and the destruction of an effect that was created. (sec-set, sec-get, sec-flush, sec-createeffect, sec-destroyeffect) -/
inductive JReach : St V → MS V X R → Prop
  | init (vals : Nat → V) : JReach (init bg vals) (MS.init vals)
  | mount {b : St V} {x : MS V X R} (fuel : Nat) : JReach b x → x.next < bg.nEff →
      (go (ofBaseM bg se stale ie limit) fuel (.spawn x.next) x).exc = false →
      JReach b ((TopOp.mount x.next fuel).run (ofBaseM bg se stale ie limit) x)
  | set {b : St V} {x : MS V X R} (i : Nat) (v : V) : JReach b x →
      JReach (set bg b i v) ((TopOp.set i v).run (ofBaseM bg se stale ie limit) x)
  | get {b : St V} {x : MS V X R} (s : Sig) : JReach b x →
      JReach { b with ds := (SvelteReactivity.get bg b.src s b.ds).1 } ((TopOp.get s).run (ofBaseM bg se stale ie limit) x)
  | flush {b b' : St V} {x : MS V X R} (n fuel : Nat) : JReach b x → flush bg n b = .ok b' →
      (go (ofBaseM bg se stale ie limit) fuel .flush x).exc = false →
      JReach b' ((TopOp.flush fuel).run (ofBaseM bg se stale ie limit) x)
  | destroy {b : St V} {x : MS V X R} (e fuel : Nat) : JReach b x → e < x.next →
      (go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x).exc = false →
      JReach (destroyTop bg e b) ((TopOp.destroy e fuel).run (ofBaseM bg se stale ie limit) x)

theorem JReach.base {b : St V} {x : MS V X R} (h : JReach bg se stale ie limit b x) : Reachable bg b := by
  induction h with
  | init vals => exact .init vals
  | mount _ _ _ _ ih => exact ih
  | set i v _ ih => exact .set i v ih
  | get s _ ih => exact .get s ih
  | flush n _ _ hf _ ih => exact .flushOk n ih hf
  | destroy e _ _ _ _ ih => exact .destroy e ih

theorem JReach.ext {b : St V} {x : MS V X R} (h : JReach bg se stale ie limit b x) :
    FReach (ofBaseM bg se stale ie limit) x := by
  induction h with
  | init vals => exact .init vals
  | mount fuel _ _ hx ih => exact .mount _ fuel ih hx
  | set i v _ ih => exact .set i v ih
  | get s _ ih => exact .get s ih
  | flush n fuel _ _ hx ih => exact .flush fuel ih hx
  | destroy e fuel _ _ hx ih => exact .destroy e fuel ih hx

/-- The relation between the two states of `JReach`: the same source values; in the base machine
  no exception propagates, no effect holds a teardown, is inert, suspended, `held` or `failed`; the
  effects of the extended machine are numbered as those of the base machine, and an effect is live
  in the extended machine exactly when it was created there and is live in the base machine. (sec-reactivity-invariant-no-lost-updates, sec-destroyeffect) -/
structure JInv (b : St V) (x : MS V X R) : Prop where
  sval : x.d.sval = b.src.val
  ok : BOK b
  failed : b.failed = []
  held : b.held = []
  susp : ∀ e, b.susp e = false
  inert : ∀ e, b.inert e = false
  next : x.next ≤ bg.nEff
  live : ∀ e, x.live e = (b.live e && decide (e < x.next))
  fresh : ∀ e, x.next ≤ e → e < bg.nEff → b.dead e = false
  tmpl : ∀ e r, x.effs e = some r → r.t = e
  recs : ∀ e, e < x.next → (x.effs e).isSome = true

/-! ### The operations of the base machine on the fragment -/

theorem base_set_fields (b : St V) (i : Nat) (v : V) :
    (set bg b i v).dead = b.dead ∧ (set bg b i v).inert = b.inert ∧ (set bg b i v).susp = b.susp ∧
    (set bg b i v).exc = b.exc ∧ (set bg b i v).td = b.td ∧ (set bg b i v).failed = b.failed ∧
    (set bg b i v).held = b.held ∧
    (set bg b i v).src.val = if bg.srcEquals i v (b.src.val i) = true then b.src.val else fset b.src.val i v := by
  unfold set
  split
  · simp
  · simp [mark]

theorem base_destroyTop (hF : BFrag bg) (b : St V) (e : Nat) (htd : ∀ e, b.td e = none) :
    (destroyTop bg e b).src = b.src ∧ (destroyTop bg e b).dead = fset b.dead e true ∧
    (destroyTop bg e b).inert = b.inert ∧ (destroyTop bg e b).susp = b.susp ∧ (destroyTop bg e b).exc = b.exc ∧
    (destroyTop bg e b).td = b.td ∧ (destroyTop bg e b).failed = b.failed ∧ (destroyTop bg e b).held = b.held := by
  unfold destroyTop
  split
  · rename_i hd
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    funext x; simp only [fset_apply]; split
    · rename_i hx; subst hx; exact hd
    · rfl
  · rw [destroy_eq, destroyKids_flat bg hF.flat]
    unfold destroyTail runTeardown
    simp [htd e]

theorem markAll_fields (S : MS V X R) (x : Sig) :
    (markAll S x).effs = S.effs ∧ (markAll S x).next = S.next ∧ (markAll S x).d = S.d := by
  unfold markAll
  exact ⟨(foldl_schedule_effs _ _).1, foldl_schedule_next _ _, (foldl_schedule_effs _ _).2⟩

theorem wr_effs_next (g : MG V X R) (st : MS V X R) (i : Nat) (v : V) :
    (wr g false st i v).effs = st.effs ∧ (wr g false st i v).next = st.next ∧
    (wr g false st i v).d.sval = (setS g.x i v st.d).sval := by
  unfold wr
  split
  · rename_i h; refine ⟨rfl, rfl, ?_⟩; simp [setS, h]
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · have he : (ensureBatch st).effs = st.effs ∧ (ensureBatch st).next = st.next ∧ (ensureBatch st).d = st.d := by
        unfold ensureBatch; split <;> exact ⟨rfl, rfl, rfl⟩
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨q1, q3, q2⟩ := markAll_fields ({ ensureBatch st with d := setS g.x i v (ensureBatch st).d, bws := (ensureBatch st).bws ++ [((ensureBatch st).bid, i, v)] } : MS V X R) (.src i)
      refine ⟨q1.trans he.1, q3.trans he.2.1, ?_⟩
      rw [q2]; show (setS g.x i v (ensureBatch st).d).sval = _; rw [he.2.2]

theorem setS_sval (g : XGraph V X R) (i : Nat) (v : V) (d : DS V X R) :
    (setS g i v d).sval = if g.srcEquals i v (d.sval i) = true then d.sval else fset d.sval i v := by
  unfold setS; split <;> simp_all

/-! ### The relation is an invariant -/

theorem jreach_inv (hbg : bg.Acyclic) (hF : BFrag bg) {b : St V} {x : MS V X R}
    (h : JReach bg se stale ie limit b x) : JInv bg b x := by
  have hg : (ofBaseM bg se stale ie limit : MG V X R).x.Acyclic := ofBase_acyclic hbg se stale ie
  have hXF := ofBaseM_frag (X := X) hF se stale ie limit
  induction h with
  | init vals =>
    refine ⟨rfl, ⟨rfl, fun _ => rfl⟩, rfl, rfl, fun _ => rfl, fun _ => rfl, Nat.zero_le _, fun e => ?_, fun e _ he => ?_,
      fun e r hr => by simp [MS.init] at hr, fun e he => by simp [MS.init] at he⟩
    · simp [MS.live, MS.init]
    · simp [init, he, hF.flat e]
  | mount fuel hr hlt hx ih =>
    rename_i b x
    obtain ⟨hs, hstk, _⟩ := mreach_inv _ hg (JReach.ext bg se stale ie limit hr).mreach
    have hsi := (freach_si _ hg hXF (JReach.ext bg se stale ie limit hr)).1
    obtain ⟨l1, l2, l3, l4, ⟨rn, hrn, hrnt⟩⟩ := go_live _ hg hXF fuel (.spawn x.next) x hs hsi hstk hx
    have hpost := (go_post _ hg fuel (.spawn x.next) hs).1
    have hrun : (TopOp.mount x.next fuel).run (ofBaseM bg se stale ie limit) x =
        { go (ofBaseM bg se stale ie limit) fuel (.spawn x.next) x with count := 0 } := by
      show settle _ = _; rw [settle_ok hx]
    rw [hrun]
    refine ⟨l4.trans ih.sval, ih.ok, ih.failed, ih.held, ih.susp, ih.inert, ?_, fun e => ?_, fun e he hlt' => ?_,
      fun e r hr' => ?_, fun e he => ?_⟩
    · show (go (ofBaseM bg se stale ie limit) fuel (.spawn x.next) x).next ≤ _
      rw [l1]; omega
    · change (go (ofBaseM bg se stale ie limit) fuel (.spawn x.next) x).live e = (b.live e && decide (e < (go (ofBaseM bg se stale ie limit) fuel (.spawn x.next) x).next))
      rw [l1]
      by_cases he : e = x.next
      · subst he
        rw [l3]
        have : b.live x.next = true := by simp [St.live, ih.fresh x.next (Nat.le_refl _) hlt, ih.inert]
        simp [this]
      · rw [l2 e he, ih.live e]
        congr 1
        simp only [decide_eq_decide]; omega
    · have he' : (go (ofBaseM bg se stale ie limit) fuel (.spawn x.next) x).next ≤ e := he
      rw [l1] at he'
      exact ih.fresh e (by omega) hlt'
    · change (go (ofBaseM bg se stale ie limit) fuel (.spawn x.next) x).effs e = some r at hr'
      by_cases he : e = x.next
      · subst he
        rw [hrn] at hr'; cases hr'; exact hrnt
      · have hlt2 : e < x.next := by
          have := hpost.good.2.1 e (by rw [hr']; rfl)
          rw [l1] at this; omega
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (ih.recs e hlt2)
        obtain ⟨q', hq', ht', _⟩ := hpost.effs e q hq
        rw [hq'] at hr'; cases hr'; rw [ht']; exact ih.tmpl e q hq
    · change e < (go (ofBaseM bg se stale ie limit) fuel (.spawn x.next) x).next at he
      change ((go (ofBaseM bg se stale ie limit) fuel (.spawn x.next) x).effs e).isSome = true
      rw [l1] at he
      by_cases he' : e = x.next
      · subst he'; rw [hrn]; rfl
      · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (ih.recs e (by omega))
        obtain ⟨q', hq', _, _⟩ := hpost.effs e q hq
        rw [hq']; rfl
  | set i v hr ih =>
    rename_i b x
    obtain ⟨e1, e2, e3⟩ := wr_effs_next (ofBaseM bg se stale ie limit) x i v
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := base_set_fields bg b i v
    have hl : ∀ y, (wr (ofBaseM bg se stale ie limit) false x i v).live y = x.live y := by
      intro y; unfold MS.live; rw [e1]
    have hbl : ∀ y, (set bg b i v).live y = b.live y := by intro y; simp [St.live, f1, f2]
    refine ⟨?_, ⟨f4.trans ih.ok.1, fun y => by rw [f5]; exact ih.ok.2 y⟩, f6.trans ih.failed, f7.trans ih.held,
      fun y => by rw [f3]; exact ih.susp y, fun y => by rw [f2]; exact ih.inert y, ?_, fun y => ?_, fun y hy hy' => ?_,
      fun y r hr' => ?_, fun y hy => ?_⟩
    · show (wr (ofBaseM bg se stale ie limit) false x i v).d.sval = _
      rw [e3, setS_sval, f8, ← ih.sval]; rfl
    · show (wr (ofBaseM bg se stale ie limit) false x i v).next ≤ _; rw [e2]; exact ih.next
    · change (wr (ofBaseM bg se stale ie limit) false x i v).live y = ((set bg b i v).live y && decide (y < (wr (ofBaseM bg se stale ie limit) false x i v).next))
      rw [hl, hbl, e2]; exact ih.live y
    · rw [f1]; exact ih.fresh y (by rw [← e2]; exact hy) hy'
    · change (wr (ofBaseM bg se stale ie limit) false x i v).effs y = some r at hr'
      rw [e1] at hr'; exact ih.tmpl y r hr'
    · change ((wr (ofBaseM bg se stale ie limit) false x i v).effs y).isSome = true
      rw [e1]; exact ih.recs y (by rw [← e2]; exact hy)
  | get s hr ih =>
    rename_i b x
    obtain ⟨hs, _, _⟩ := mreach_inv _ hg (JReach.ext bg se stale ie limit hr).mreach
    have hsi := (freach_si _ hg hXF (JReach.ext bg se stale ie limit hr)).1
    have hrd : (TopOp.get s).run (ofBaseM bg se stale ie limit) x =
        ({ x with d := { (XM.get (ofBaseM bg se stale ie limit).x s x.d).1 with lw := [] } } : MS V X R) :=
      readE_untracked _ hXF hsi.1.1 s
    rw [hrd]
    have hsv : (XM.get (ofBaseM bg se stale ie limit).x s x.d).1.sval = x.d.sval := (get_frame _ hg hs.1 s).sval
    refine ⟨hsv.trans ih.sval, ih.ok, ih.failed, ih.held, ih.susp, ih.inert, ih.next, fun y => ih.live y,
      fun y hy hy' => ih.fresh y hy hy', fun y r hr' => ih.tmpl y r hr', fun y hy => ih.recs y hy⟩
  | flush n fuel hr hf hx ih =>
    rename_i b b' x
    obtain ⟨hs, hstk, _⟩ := mreach_inv _ hg (JReach.ext bg se stale ie limit hr).mreach
    have hsi := (freach_si _ hg hXF (JReach.ext bg se stale ie limit hr)).1
    have l : LK x (go (ofBaseM bg se stale ie limit) fuel .flush x) := go_live _ hg hXF fuel .flush x hs hsi hstk hx
    have hpost := (go_post _ hg fuel .flush hs).1
    have bp := flush_bp bg hF n b b' ih.ok hf
    have hheld : b'.held = [] := by
      by_cases hsc : b.sched = []
      · rw [(flush_dropped (g := bg) n b b').2.2 hsc] at hf; cases hf; exact ih.held
      · exact flush_clears_held (g := bg) n b b' hsc hf
    have hrun : (TopOp.flush fuel).run (ofBaseM bg se stale ie limit) x =
        { go (ofBaseM bg se stale ie limit) fuel .flush x with count := 0 } := by
      show settle _ = _; rw [settle_ok hx]
    rw [hrun]
    have hbl : ∀ y, b'.live y = b.live y := by intro y; simp [St.live, bp.dead, bp.inert]
    refine ⟨?_, bp.ok ih.ok, bp.failed ih.failed, hheld, fun y => by rw [bp.susp]; exact ih.susp y,
      fun y => by rw [bp.inert]; exact ih.inert y, ?_, fun y => ?_, fun y hy hy' => ?_, fun y r hr' => ?_, fun y hy => ?_⟩
    · show (go (ofBaseM bg se stale ie limit) fuel .flush x).d.sval = _
      rw [l.2.2, ih.sval, bp.src]
    · show (go (ofBaseM bg se stale ie limit) fuel .flush x).next ≤ _; rw [l.1]; exact ih.next
    · show (go (ofBaseM bg se stale ie limit) fuel .flush x).live y = (b'.live y && decide (y < (go (ofBaseM bg se stale ie limit) fuel .flush x).next))
      rw [l.2.1, hbl, l.1]; exact ih.live y
    · rw [bp.dead]; exact ih.fresh y (by rw [← l.1]; exact hy) hy'
    · change (go (ofBaseM bg se stale ie limit) fuel .flush x).effs y = some r at hr'
      have hlt : y < x.next := by
        have := hpost.good.2.1 y (by rw [hr']; rfl); rw [l.1] at this; exact this
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (ih.recs y hlt)
      obtain ⟨q', hq', ht', _⟩ := hpost.effs y q hq
      rw [hq'] at hr'; cases hr'; rw [ht']; exact ih.tmpl y q hq
    · change ((go (ofBaseM bg se stale ie limit) fuel .flush x).effs y).isSome = true
      change y < (go (ofBaseM bg se stale ie limit) fuel .flush x).next at hy
      rw [l.1] at hy
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (ih.recs y hy)
      obtain ⟨q', hq', _, _⟩ := hpost.effs y q hq
      rw [hq']; rfl
  | destroy e fuel hr hlt hx ih =>
    rename_i b x
    obtain ⟨hs, hstk, _⟩ := mreach_inv _ hg (JReach.ext bg se stale ie limit hr).mreach
    have hsi := (freach_si _ hg hXF (JReach.ext bg se stale ie limit hr)).1
    obtain ⟨l1, l2, l3, l4⟩ := go_live _ hg hXF fuel (.destroyE e) x hs hsi hstk hx
    have hpost := (go_post _ hg fuel (.destroyE e) hs).1
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := base_destroyTop bg hF b e ih.ok.2
    have hrun : (TopOp.destroy e fuel).run (ofBaseM bg se stale ie limit) x =
        { go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x with count := 0 } := by
      show settle _ = _; rw [settle_ok hx]
    rw [hrun]
    refine ⟨?_, ⟨d5.trans ih.ok.1, fun y => by rw [d6]; exact ih.ok.2 y⟩, d7.trans ih.failed, d8.trans ih.held,
      fun y => by rw [d4]; exact ih.susp y, fun y => by rw [d3]; exact ih.inert y, ?_, fun y => ?_, fun y hy hy' => ?_,
      fun y r hr' => ?_, fun y hy => ?_⟩
    · show (go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x).d.sval = _
      rw [l4, ih.sval, d1]
    · show (go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x).next ≤ _; rw [l1]; exact ih.next
    · show (go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x).live y = ((destroyTop bg e b).live y && decide (y < (go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x).next))
      rw [l1]
      by_cases hy : y = e
      · subst hy; rw [l3]; simp [St.live, d2]
      · rw [l2 y hy, ih.live y]; simp [St.live, d2, d3, fset_apply, hy]
    · have hy2 : x.next ≤ y := by
        have : (go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x).next ≤ y := hy
        rw [l1] at this; exact this
      have hne : y ≠ e := by omega
      rw [d2, fset_apply, ite_eq_right hne]; exact ih.fresh y hy2 hy'
    · change (go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x).effs y = some r at hr'
      have hlt2 : y < x.next := by
        have := hpost.good.2.1 y (by rw [hr']; rfl); rw [l1] at this; exact this
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (ih.recs y hlt2)
      obtain ⟨q', hq', ht', _⟩ := hpost.effs y q hq
      rw [hq'] at hr'; cases hr'; rw [ht']; exact ih.tmpl y q hq
    · change ((go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x).effs y).isSome = true
      change y < (go (ofBaseM bg se stale ie limit) fuel (.destroyE e) x).next at hy
      rw [l1] at hy
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (ih.recs y hy)
      obtain ⟨q', hq', _, _⟩ := hpost.effs y q hq
      rw [hq']; rfl

/-- **Agreement at the end of each flush** (sec-annex-d-lean-machine-sim; req reactivity.inv.no-lost-updates,
  req batch.inv.flush-completeness, req batch.flushsync.applies). For a graph of the base machine
  whose effects are top-level effects that only read signals and return no teardown, run side by
  side with its translation in the extended machine by the same operations from outside any
  reaction: after every `flushSync()` that completes in both machines, the same source values hold,
  an effect is live in the extended machine exactly when it has been created there and is live in
  the base machine, and every live effect has, in both machines, completed a run, is clean in the
  base machine, and its last run read the same signals with the same values in both machines. -/
theorem sim_flush (hbg : bg.Acyclic) (hstd : bg.Std) (hF : BFrag bg) {b b' : St V} {x : MS V X R}
    (hj : JReach bg se stale ie limit b x) (n fuel : Nat) (hbf : flush bg n b = .ok b')
    (hxf : (go (ofBaseM bg se stale ie limit) fuel .flush x).exc = false) :
    ((TopOp.flush fuel).run (ofBaseM bg se stale ie limit) x).d.sval = b'.src.val ∧
    (∀ e, ((TopOp.flush fuel).run (ofBaseM bg se stale ie limit) x).live e =
      (b'.live e && decide (e < ((TopOp.flush fuel).run (ofBaseM bg se stale ie limit) x).next))) ∧
    ∀ e, ((TopOp.flush fuel).run (ofBaseM bg se stale ie limit) x).live e = true →
      ∃ r, ((TopOp.flush fuel).run (ofBaseM bg se stale ie limit) x).effs e = some r ∧ r.ran = true ∧
        b'.effStatus e = .clean ∧ b'.effRan e = true ∧
        ∀ s v, lookup (b'.effDeps e) s = some v ↔ lookup r.deps s = some (.ok v) := by
  have hj' := JReach.flush n fuel hj hbf hxf
  have hi := jreach_inv bg se stale ie limit hbg hF hj'
  refine ⟨hi.sval, hi.live, fun e hl => ?_⟩
  have hg : (ofBaseM bg se stale ie limit : MG V X R).x.Acyclic := ofBase_acyclic hbg se stale ie
  have hXF := ofBaseM_frag (X := X) hF se stale ie limit
  -- the extended machine
  obtain ⟨r, hr, hran, hdeps, hreads⟩ := flush_values _ hg hXF (JReach.ext bg se stale ie limit hj) fuel hxf e hl
  generalize hx' : (TopOp.flush fuel).run (ofBaseM bg se stale ie limit) x = x' at hj' hi hl hr hdeps hreads ⊢
  have hrt : r.t = e := hi.tmpl e r hr
  have hfr := JReach.ext bg se stale ie limit hj'
  obtain ⟨hs', _, _⟩ := mreach_inv _ hg hfr.mreach
  have hsi' := (freach_si _ hg hXF hfr).1
  have hinv : XM.Inv (ofBase bg se stale ie) x'.d := (dreach_inv _ hg hs'.1).1
  have hσ : ∀ s, trueVal bg (DS.src x'.d) s = trueVal bg b'.src s := trueVal_val bg hi.sval
  -- an up-to-date signal holds its meaning
  have hcur : ∀ s, XM.fresh x'.d s → x'.d.cur s = .ok (trueVal bg b'.src s) := by
    intro s hfs
    rw [← hσ s]
    cases s with
    | src i => rfl
    | der j =>
      have := agree hbg hinv hsi'.1.2 j hfs
      simp only [DS.cur, this, Option.getD_some, trueVal]
  -- the replay of the function of `e`
  have hval : ∀ s y, lookup r.deps s = some y → y = .ok (trueVal bg b'.src s) := by
    intro s y hy
    obtain ⟨dp, hdp, hds, hdv⟩ := lookup_mem hy
    obtain ⟨_, hfs, hc⟩ := hdeps dp hdp
    rw [← hdv, ← hc, ← hds]; exact hcur _ hfs
  have hrep : ∀ s, s ∈ (bg.eff e).pre (trueVal bg b'.src) ↔ (lookup r.deps s).isSome = true := by
    intro s
    have h1 : treadsE x'.d.cur (liftE (bg.eff e) : EP V X) = treadsE (fun s => (.ok (trueVal bg b'.src s) : Except X V)) (liftE (bg.eff e)) := by
      apply treadsE_congr
      intro s' hs'
      have : (lookup r.deps s').isSome = true := by
        have := (hreads s').1; rw [hrt] at this; exact this hs'
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp this
      obtain ⟨dp, hdp, hds, _⟩ := lookup_mem hy
      rw [← hds]; exact hcur _ (hdeps dp hdp).2.1
    rw [← treadsE_lift (X := X) _ (bg.eff e) (hF.ro e), ← h1]
    have := hreads s
    rw [hrt] at this
    exact this
  -- the base machine
  have hlt : e < bg.nEff := by
    obtain ⟨q, hq, _⟩ := live_some hl
    have := hs'.2.1 e (by rw [hq]; rfl)
    exact Nat.lt_of_lt_of_le this hi.next
  have hbl : b'.live e = true := by
    have := hi.live e; rw [hl] at this; simp at this; exact this.1
  obtain ⟨hc, hbran, hbdeps, hbpre, hbexact⟩ := SvelteReactivity.no_lost_updates hbg hstd (JReach.base bg se stale ie limit hj) n hbf e hlt
    hbl (by rw [hi.held]; simp) (.inl (hi.susp e)) (by rw [hi.failed]; simp)
  have hrw := reachesWrite_ro (trueVal bg b'.src) (bg.eff e) (hF.ro e)
  refine ⟨r, hr, hran, hc, hbran, fun s v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨d, hd, hds, hdv⟩ := lookup_mem h
    have hpre : s ∈ (bg.eff e).pre (trueVal bg b'.src) := by rw [← hds]; exact hbexact hrw d hd
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hrep s).1 hpre)
    rw [hy, hval s y hy, ← hdv, (hbdeps d hd).2.1, hds]
  · have hpre : s ∈ (bg.eff e).pre (trueVal bg b'.src) := (hrep s).2 (by rw [h]; rfl)
    have := hval s _ h
    cases this
    exact (hbpre s hpre).1

end

end SvelteReactivity.XSim
