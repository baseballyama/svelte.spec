/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-13: the requirements of `on`
  (sec-svelte-events), for every world that a program produces (`WReach`, which `svelte-model events-on`
  runs), every event and whatever the functions of user code do, also when they add and remove listeners
  and dispatch events during a dispatch:

  * `on_call`, `on_called`, `on_called_other` (lib.events.on.listener);
  * `on_remove`, `removed_during` (lib.events.on.remove);
  * `on_order` (lib.events.on.order);
  * `on_stop`, `on_stop_only`, `on_stop_excepted` (lib.events.on.stop);
  * `on_once`, `on_signal`, `on_signal_aborted`, `on_passive` (lib.events.on.options);
  * `on_untracked`, `on_context`, `dispatch_reads`, `effect_reads` (lib.events.on.untracked).
-/
import SvelteRender.Pkg21StdlibMotion13Called

namespace SvelteRender.Pkg21StdlibMotion13

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (stopsB throwsB defaultPassive invokeI_flags invokeI_stopper Flags
  StoppedFor fold_keeps invokeI_managed walkCalls mem_walkCalls)

/-! ## lib.events.on.listener -/

/-- **Every call of a listener added with `on` is that of one call `on(target, type, fn, opts)`**
    (lib.events.on.listener, lib.events.on.options): the event has that type, the function called is `fn`,
    its this value is the target and the event is its only argument, and the listener has the options given,
    in the phase of the option `capture`. -/
theorem on_call {P : Prog} {w : W} (h : WReach P w) {o : Obs} (ho : o ∈ w.trace)
    (hk : o.call.kind = .managed) : ∃ r ∈ w.regs, r.target = o.this ∧ r.type = o.type ∧
      r.uid = o.call.h.uid ∧ r.fn = o.call.h.fn ∧ r.opts = o.call.h.opts ∧ o.args = [o.ev] ∧
      o.call.capture = r.opts.capture := by
  have hi := (reach_inv h).trace.obs o ho
  obtain ⟨h1, h2⟩ := hi.reg hk
  exact ⟨_, h1, by rw [hi.this, hi.own (by rw [hk]; simp)]; rfl, rfl, rfl, rfl, rfl, hi.args, h2⟩

/-- After `on(x, t, f, o)`, for any target `x` and unless the signal is aborted, `x` has the listener
    (lib.events.on.listener). -/
theorem on_adds {P : Prog} {w : W} (h : WReach P w) {x : Nat} (hx : x < w.doc.size) (t : String) (f : Nat) (o : Opts)
    (hs : ∀ a, o.signal = some a → a ∉ w.aborted) :
    .managed t o.capture ⟨w.next, f, o⟩ ∈ ((on w x t f o).doc.nd x).listeners := by
  have hns : ¬ (o.signal.any w.aborted.contains = true) := by
    cases ho : o.signal with
    | none => simp
    | some a => simpa using hs a ho
  unfold on
  rcases addEventListener_cases w true x t f o with ⟨e, hc⟩ | ⟨_, e⟩ <;> rw [e]
  · -- the target has the same listener: the callback is not new
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact absurd hc hns
    · obtain ⟨l, hl, hsame⟩ := List.any_eq_true.mp hc
      cases l with
      | native => simp [sameLis] at hsame
      | root => simp [sameLis] at hsame
      | managed u c g =>
        simp only [ite_true, sameLis, Bool.and_eq_true, beq_iff_eq] at hsame
        have := (reach_inv h).lis.next x _ (mem_own.mpr ⟨hl, rfl⟩) g.uid rfl
        have h2 := hsame.2; omega
  · have := step_listeners w.doc true x t o.capture ⟨w.next, f, o⟩ x
    simp only [ite_true, hx, and_self] at this
    simp only [ite_true]
    rw [this]; simp

/-- The invariant after a dispatch, and what it says about the dispatch. -/
theorem disp_done {P : Prog} {w : W} (h : Inv P w) (n : Nat) (e : Ev) :
    let s := wrun (envOf (disp P n) P e w) e.bubbles w
    let r : Disp := ⟨w.evs, e, Pkg12Events01.eventPath w.doc e.composed e.target, s.own, s.canceled⟩
    (disp P (n + 1) e w).done = s.w.done ++ [r] ∧ Good P (disp P (n + 1) e w) r ∧
      ∀ o ∈ r.own, ObsOK P (disp P (n + 1) e w).regs o := by
  intro s r
  have h1 := disp_ind (inv_closed P) (n + 1) e w h
  have hd : (disp P (n + 1) e w).done = s.w.done ++ [r] := rfl
  have hg : Good P (disp P (n + 1) e w) r := h1.done r (by rw [hd]; simp)
  exact ⟨hd, hg, fun o ho => h1.trace.obs o (hg.2.1 o ho).1⟩

/-- **A handler added with `on` is called when an event of its type is dispatched**
    (lib.events.on.listener): the target `x` has the listener (`on_adds`), it is on the event path at `j`,
    and, for a listener without the option `capture`, the event bubbles or `x` is its target. The dispatch
    (the last one that ended, `r`) calls the handler exactly once, with `x` as the this value, the event as
    its only argument, no active reaction and no active effect; or a function of user code that the
    dispatch called prevents it (`disturbs`): it stops propagation, throws, or runs a statement that can
    remove listeners. -/
theorem on_called {P : Prog} {w : W} (h : WReach P w) (n : Nat) (e : Ev) {x : Nat} {c : Bool} {hd : Hd}
    (hL : .managed e.type c hd ∈ (w.doc.nd x).listeners) {j : Nat}
    (hj : (nodesOf (Pkg12Events01.eventPath w.doc e.composed e.target))[j]? = some x)
    (hp : c = true ∨ j ∈ bubbleEntries (Pkg12Events01.eventPath w.doc e.composed e.target) e.bubbles) :
    ∃ r, (disp P (n + 1) e w).done.getLast? = some r ∧ r.ev = w.evs ∧ r.e = e ∧
      ((∃ o ∈ r.own, disturbs P o.call.h.fn = true) ∨
        ∃ o, callsOf hd.uid r.own = [o] ∧ o.call.h = hd ∧ o.this = x ∧ o.args = [r.ev] ∧
          o.reaction = false ∧ o.effect = false) := by
  have hi := reach_inv h
  obtain ⟨h1, _, h3⟩ := disp_done hi n e
  refine ⟨_, by rw [h1, List.getLast?_append]; rfl, rfl, rfl, ?_⟩
  refine (listener_called hi.lis n e hL hj hp).imp id fun ⟨o, ho, _, _, hc, ht, ha⟩ => ?_
  have hm : o ∈ callsOf hd.uid (wrun (envOf (disp P n) P e w) e.bubbles w).own := by rw [ho]; exact List.mem_singleton.mpr rfl
  have := (h3 o (mem_callsOf.mp hm).1).quiet (by rw [hc]; simp)
  exact ⟨o, by simpa using ho, by rw [hc], ht, by simpa using ha, this⟩

/-! ### Targets that are not nodes -/

/-- What user code does not change: the tree, the delegated handlers, and which targets are not nodes. -/
structure Tree (w w' : W) : Prop where
  size : w'.doc.size = w.doc.size
  nd : ∀ y, (w'.doc.nd y).parent = (w.doc.nd y).parent ∧ (w'.doc.nd y).host = (w.doc.nd y).host
  other : w'.other = w.other

theorem Tree.trans {a b c : W} (h1 : Tree a b) (h2 : Tree b c) : Tree a c :=
  ⟨h2.size.trans h1.size, fun y => ⟨(h2.nd y).1.trans (h1.nd y).1, (h2.nd y).2.trans (h1.nd y).2⟩,
    h2.other.trans h1.other⟩

theorem addEventListener_tree (w : W) (m : Bool) (x : Nat) (t : String) (f : Nat) (o : Opts) :
    Tree w (addEventListener w m x t f o) := by
  rcases addEventListener_cases w m x t f o with ⟨e, _⟩ | ⟨_, e⟩ <;> rw [e]
  · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩
  · have key : ∀ op : Op Hd, (∃ k, op = .managed x t o.capture k ∨ op = .native x t o.capture k) →
        (step w.doc op).size = w.doc.size ∧ ∀ y, ((step w.doc op).nd y).parent = (w.doc.nd y).parent ∧
          ((step w.doc op).nd y).host = (w.doc.nd y).host := by
      rintro op ⟨k, rfl | rfl⟩ <;>
      · unfold step
        split
        · refine ⟨rfl, fun y => ?_⟩
          simp only [Op.run, Doc.upd]; split
          · rename_i e; subst e; exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    have := key (if m then .managed x t o.capture ⟨w.next, f, o⟩ else .native x t o.capture ⟨w.next, f, o⟩)
      ⟨_, by cases m <;> simp <;> rfl⟩
    exact ⟨this.1, this.2, rfl⟩

theorem tree_closed (P : Prog) (w0 : W) : Closed P Grow (Tree w0) where
  get _ _ h := ⟨h.size, h.nd, h.other⟩
  on w x t f o h := by
    have := h.trans (addEventListener_tree w true x t f o)
    exact ⟨this.size, this.nd, this.other⟩
  listen w x t f o h := h.trans (addEventListener_tree w false x t f o)
  off w i h := by unfold off; split <;> exact ⟨h.size, h.nd, h.other⟩
  abort _ _ h := ⟨h.size, h.nd, h.other⟩
  ctx _ _ _ h := ⟨h.size, h.nd, h.other⟩
  once w b l _ h := by unfold dropOnce; split <;> exact ⟨h.size, h.nd, h.other⟩
  pushDel _ _ _ _ _ _ _ _ h := ⟨h.size, h.nd, h.other⟩
  pushOwn _ _ _ _ _ _ _ _ _ _ h _ _ _ _ := ⟨h.size, h.nd, h.other⟩
  start _ h := ⟨h.size, h.nd, h.other⟩
  done _ _ _ _ h _ := ⟨h.size, h.nd, h.other⟩
  oof _ h := ⟨h.size, h.nd, h.other⟩

/-- A target that is not a node has no parent and no host. -/
def OtherOK (w : W) : Prop :=
  ∀ x ∈ w.other, 2 ≤ x ∧ x < w.doc.size ∧ (w.doc.nd x).parent = none ∧ (w.doc.nd x).host = none

theorem OtherOK.tree {w w' : W} (h : OtherOK w) (ht : Tree w w') : OtherOK w' := by
  intro x hx
  rw [ht.other] at hx
  obtain ⟨a, b, c, d⟩ := h x hx
  exact ⟨a, by rw [ht.size]; exact b, by rw [(ht.nd x).1]; exact c, by rw [(ht.nd x).2]; exact d⟩

theorem runEffect_tree (P : Prog) (n : Nat) (w : W) (i : Nat) : Tree w (runEffect (disp P n) w i) := by
  unfold runEffect
  split
  · rename_i f _
    have := actsN_ind (tree_closed P w) n f.body
      { ({ w with runs := w.runs ++ [i] } : W) with act := some [], aeff := true }
      ⟨rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩
    exact ⟨this.size, this.nd, this.other⟩
  · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩

theorem OtherOK.step {P : Prog} {w : W} (h : OtherOK w) (hd : DInv w.doc) (n : Nat) (o : Step) :
    OtherOK (wstep P n w o) := by
  have hreg : ∀ (d : Doc Hd) (t : String) x, d.size = w.doc.size → (d.nd x).parent = (w.doc.nd x).parent →
      (d.nd x).host = (w.doc.nd x).host → (d.register t).size = w.doc.size ∧
        ((d.register t).nd x).parent = (w.doc.nd x).parent ∧ ((d.register t).nd x).host = (w.doc.nd x).host := by
    intro d t x h1 h2 h3
    obtain ⟨a, b, _, _, _, c, _⟩ := register_nd d t x
    exact ⟨c.trans h1, a.trans h2, b.trans h3⟩
  -- an operation on another node, or that keeps the tree
  have key : ∀ op : Op Hd, (∀ x ∈ w.other, w.doc.size ≤ (Pkg12Events01.step w.doc op).size ∧
      ((Pkg12Events01.step w.doc op).nd x).parent = (w.doc.nd x).parent ∧
      ((Pkg12Events01.step w.doc op).nd x).host = (w.doc.nd x).host) → OtherOK (w.tree op) := by
    intro op hop x hx
    obtain ⟨a, b, c, d⟩ := h x hx
    obtain ⟨e, f, g⟩ := hop x hx
    exact ⟨a, Nat.lt_of_lt_of_le b e, f.trans c, g.trans d⟩
  have hupd : ∀ (y : Nat) (f : Nd Hd → Nd Hd) x, (y = x → (f (w.doc.nd x)).parent = (w.doc.nd x).parent ∧
      (f (w.doc.nd x)).host = (w.doc.nd x).host) → ((w.doc.upd y f).nd x).parent = (w.doc.nd x).parent ∧
      ((w.doc.upd y f).nd x).host = (w.doc.nd x).host := by
    intro y f x hf
    by_cases e : x = y
    · subst e; rw [upd_self]; exact hf rfl
    · rw [upd_other _ _ e]; exact ⟨rfl, rfl⟩
  have hnew : ∀ x ∈ w.other, x ≠ w.doc.size := fun x hx => Nat.ne_of_lt (h x hx).2.1
  have hsame : ∀ op : Op Hd, op.ok w.doc = false → ∀ x, w.doc.size ≤ (Pkg12Events01.step w.doc op).size ∧
      ((Pkg12Events01.step w.doc op).nd x).parent = (w.doc.nd x).parent ∧
      ((Pkg12Events01.step w.doc op).nd x).host = (w.doc.nd x).host := by
    intro op ho x; unfold Pkg12Events01.step; rw [ho]; exact ⟨Nat.le_refl _, rfl, rfl⟩
  have hok : ∀ op : Op Hd, (∀ x ∈ w.other, w.doc.size ≤ (op.run w.doc).size ∧
      ((op.run w.doc).nd x).parent = (w.doc.nd x).parent ∧
      ((op.run w.doc).nd x).host = (w.doc.nd x).host) → OtherOK (w.tree op) := by
    intro op hop
    refine key op fun x hx => ?_
    cases ho : op.ok w.doc with
    | false => exact hsame op ho x
    | true => unfold Pkg12Events01.step; rw [ho]; exact hop x hx
  have hcreate : OtherOK (w.tree .create) := hok _ fun x hx => by
    simp [Op.run, hnew x hx]
  cases o with
  | create => exact hcreate
  | target =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hs := hd.size
      have hr : (w.tree .create).doc = Op.create.run w.doc := rfl
      refine ⟨hs, ?_, ?_, ?_⟩
      · show w.doc.size < (w.tree .create).doc.size
        rw [hr]; exact Nat.lt_succ_self _
      · show ((w.tree .create).doc.nd w.doc.size).parent = none
        rw [hr]; simp [Op.run]
      · show ((w.tree .create).doc.nd w.doc.size).host = none
        rw [hr]; simp [Op.run]
    · exact hcreate x hx
  | attachShadow a c =>
    simp only [wstep]; split
    · exact h
    · exact hok _ fun x hx => by simp [Op.run, hnew x hx]
  | insert y p =>
    simp only [wstep]; split
    · exact h
    · rename_i hn
      refine hok _ fun x hx => ⟨Nat.le_refl _, hupd y (fun n => { n with parent := some p }) x fun e => ?_⟩
      subst e
      simp only [W.isOther, Bool.or_eq_true, not_or] at hn
      exact absurd (List.contains_iff_mem.mpr hx) hn.1
  | remove y =>
    refine hok _ fun x hx => ⟨Nat.le_refl _, hupd y (fun n => { n with parent := none }) x fun e => ?_⟩
    exact ⟨(h x hx).2.2.1.symm, rfl⟩
  | disable y b =>
    simp only [wstep]; split
    · exact h
    · exact hok _ fun x _ => ⟨Nat.le_refl _, hupd y (fun n => { n with disabled := b }) x fun _ => ⟨rfl, rfl⟩⟩
  | register t =>
    exact hok _ fun x _ => by
      obtain ⟨a, b, c⟩ := hreg w.doc t x rfl rfl rfl
      exact ⟨Nat.le_of_eq a.symm, b, c⟩
  | mount r =>
    simp only [wstep]; split
    · exact h
    · refine hok _ fun x _ => ?_
      obtain ⟨a, b, _⟩ := listen_nd ({ w.doc with roots := r :: w.doc.roots } : Doc Hd) w.doc.registered x
      exact ⟨Nat.le_refl _, a, b⟩
  | unmount r =>
    refine hok _ fun x _ => ⟨Nat.le_refl _, ?_⟩
    simp only [Op.run]; split <;> exact ⟨rfl, rfl⟩
  | delegate y t f =>
    simp only [wstep]; split
    · exact h
    · refine hok _ fun x _ => ?_
      obtain ⟨a, b⟩ := hupd y (fun n => { n with dels := setDel n.dels t (f.map fun f => ⟨0, f, {}⟩) }) x
        fun _ => ⟨rfl, rfl⟩
      obtain ⟨a, b, c⟩ := hreg (w.doc.upd y fun n => { n with dels := setDel n.dels t (f.map fun f => ⟨0, f, {}⟩) }) t x
        rfl a b
      exact ⟨Nat.le_of_eq a.symm, b, c⟩
  | run as => exact h.tree (actsN_ind (tree_closed P w) n as w ⟨rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩)
  | effect as =>
    exact h.tree (Tree.trans (b := { w with effs := w.effs ++ [⟨as, []⟩] }) ⟨rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩
      (runEffect_tree P n _ _))
  | set s =>
    simp only [wstep]
    generalize (List.range w.effs.length).filter _ = is
    clear key hupd hnew hsame hok hcreate hreg hd s
    induction is generalizing w with
    | nil => exact h
    | cons i is ih => exact ih (h.tree (runEffect_tree P n w i))

theorem reach_other {P : Prog} {w : W} (h : WReach P w) : OtherOK w := by
  obtain ⟨os, rfl⟩ := h
  have : ∀ (os : List (Nat × Step)) (w : W), Inv P w → OtherOK w → OtherOK (wsteps P w os) := by
    intro os
    induction os with
    | nil => exact fun _ _ h => h
    | cons o os ih => exact fun w hi h => ih _ (hi.step o.1 o.2) (h.step hi.lis.doc o.1 o.2)
  exact this os {} (inv_init P) (by intro x hx; cases hx)

/-- The event path of a target that is not a node is the target alone. -/
theorem other_path {P : Prog} {w : W} (h : WReach P w) {x : Nat} (hx : x ∈ w.other) (c : Bool) :
    Pkg12Events01.eventPath w.doc c x = [{ node := x, isTarget := true }] := by
  obtain ⟨a, b, p, q⟩ := reach_other h x hx
  have h0 : x ≠ 0 := by omega
  obtain ⟨m, hm⟩ : ∃ m, w.doc.size = m + 1 := ⟨w.doc.size - 1, by omega⟩
  simp [Pkg12Events01.eventPath, hm, pathFrom, p, q, h0]

/-- **`on` works for an `EventTarget` that is not a node, such as a `MediaQueryList`**
    (lib.events.on.listener): an event of the type dispatched on it, bubbling or not, calls the handler once,
    with the target as the this value and the event as its only argument, for every phase, unless a listener
    of the same target that was called earlier prevents it. -/
theorem on_called_other {P : Prog} {w : W} (h : WReach P w) (n : Nat) (e : Ev) (hx : e.target ∈ w.other)
    {c : Bool} {hd : Hd} (hL : .managed e.type c hd ∈ (w.doc.nd e.target).listeners) :
    ∃ r, (disp P (n + 1) e w).done.getLast? = some r ∧ r.ev = w.evs ∧ r.e = e ∧
      ((∃ o ∈ r.own, disturbs P o.call.h.fn = true) ∨
        ∃ o, callsOf hd.uid r.own = [o] ∧ o.call.h = hd ∧ o.this = e.target ∧ o.args = [r.ev] ∧
          o.reaction = false ∧ o.effect = false) := by
  have hp := other_path h hx e.composed
  exact on_called h n e hL (j := 0) (by rw [hp]; rfl) (.inr (by rw [hp]; simp [bubbleEntries]))

/-! ## lib.events.on.remove -/

theorem dropLis_none {d : Doc Hd} {p : Nat → Lis Hd → Bool}
    (h : ∀ y, ∀ l ∈ own d y, p y l = false) : dropLis d p = d := by
  unfold dropLis
  cases d with
  | mk size nd registered roots =>
    simp only [Doc.mk.injEq, true_and, and_true]
    funext y
    have : ((nd y).listeners.filter fun l => isRootAny l || !p y l) = (nd y).listeners :=
      List.filter_eq_self.mpr fun l hl => by
        cases hr : isRootAny l with
        | true => rfl
        | false => simpa using h y l (mem_own.mpr ⟨hl, hr⟩)
    simp only [this]

/-- After the function that the call number `i` of `on` returned was called, no target has the listener. -/
theorem off_gone {w : W} (h : LInv w) {i : Nat} {r : Reg} (hr : w.regs[i]? = some r) :
    Gone r.uid (off w i) := by
  have hm := List.mem_of_getElem? hr
  unfold off
  rw [hr, gone_iff]
  refine ⟨h.regNext r hm, fun y l hl hu => ?_⟩
  simp only [removeEventListener, own_drop, List.mem_filter] at hl
  obtain ⟨h1, h2⟩ := hl
  cases l with
  | root t => simp [uidOf] at hu
  | native t c g =>
    simp only [uidOf, Option.some.injEq] at hu
    exact h.natReg y t c g h1 r hm hu.symm
  | managed t c g =>
    simp only [uidOf, Option.some.injEq] at hu
    have he := h.regUniq _ (h.reg y t c g h1) r hm hu
    have hc := h.cap y _ h1
    subst he
    simp only [optsOf, capOf] at hc
    simp [regOf, isReg, hc] at h2

/-- The remove function of a listener that is gone does nothing. -/
theorem off_noop {w : W} {i : Nat} {r : Reg} (hr : w.regs[i]? = some r) (hg : Gone r.uid w) : off w i = w := by
  unfold off
  rw [hr]
  simp only [removeEventListener]
  rw [dropLis_none]
  intro y l hl
  have := (gone_iff.mp hg).2 y l hl
  cases l with
  | root => simp [isReg]
  | native => simp [isReg]
  | managed t c g =>
    simp only [uidOf, ne_eq, Option.some.injEq] at this
    simp [isReg, this]

/-- **The function that `on` returned removes the listener; calling it again has no effect**
    (lib.events.on.remove). `r` is what the call number `i` of `on` was given. After the function was
    called: whatever steps `os` the program makes, with any events, the handler is not called by the
    listener again (`2`); the listener is gone from every target (`1`), whatever the option `capture`; and
    at any later time, calling the function changes nothing in the world (`3`). The other listeners stay
    (`4`). -/
theorem on_remove {P : Prog} {w : W} (h : WReach P w) {i : Nat} {r : Reg} (hr : w.regs[i]? = some r) :
    Gone r.uid (off w i) ∧
    (∀ os, callsOf r.uid (wsteps P (off w i) os).trace = callsOf r.uid w.trace) ∧
    (∀ os, off (wsteps P (off w i) os) i = wsteps P (off w i) os) ∧
    ∀ y, ∀ l ∈ (w.doc.nd y).listeners, uidOf l ≠ some r.uid → l ∈ ((off w i).doc.nd y).listeners := by
  have hi := reach_inv h
  have hg := off_gone hi.lis hr
  have hi' : Inv P (off w i) := (inv_closed P).off w i hi
  have hr' : (off w i).regs[i]? = some r := (off_grow w i).regs i r hr
  refine ⟨hg, fun os => ?_, fun os => ?_, fun y l hl hu => ?_⟩
  · rw [((steps_grow os hi').gone _ hg).2, (off_trace w i).1]
  · exact off_noop ((steps_grow os hi').regs i r hr') ((steps_grow os hi').gone _ hg).1
  · unfold off; rw [hr]
    refine mem_dropLis.mpr ⟨hl, ?_⟩
    cases l with
    | root => exact .inl rfl
    | native => exact .inr (by simp [isReg])
    | managed t c g =>
      simp only [uidOf, ne_eq, Option.some.injEq] at hu
      exact .inr (by simp [isReg, hu])

/-- The listeners `ls` of a target, and then the targets `js`, in a phase of a dispatch. -/
theorem rest_grow {P : Prog} {n : Nat} {X : Env1} (hX : X.D = disp P n) (hP : X.P = P) (cap : Bool)
    (j b : Nat) (ls : List (Lis Hd)) (js : List Nat) (s : DS) :
    Grow s.w (js.foldl (wnode X cap) (ls.foldl (winvoke X j b cap) s)).w := by
  have hC : KeepsCtx X.D := by rw [hX]; exact disp_ctx P n
  have hI := grow_closed P s.w
  have ha : ∀ as w, Grow s.w w → Grow s.w (acts X.D as w) := fun as w h => by
    rw [hX]; exact h.trans (acts_grow P n as w)
  have hs : Slack fun s' : DS => Grow s.w s'.w := ⟨fun _ _ _ h => hI.ctx _ _ _ h, fun _ _ _ _ _ h => h⟩
  have hl : ∀ b l, LisStep X b l (fun _ _ => True) fun s' : DS => Grow s.w s'.w := fun b l =>
    ⟨fun s' x g _ hn hq => ha _ _ (hI.pushDel s'.w _ _ _ g x b hn hq), fun s' hp hq => hI.once _ b l hp hq,
      fun s0 s' c hp h0 _ ht hq hk hn hat hph => by
        have := hI.pushOwn s0.w s'.w X.ev X.E.type c b l hp h0 trivial hq hk hn hat hph
        rw [← hP] at this
        exact ha _ _ this⟩
  exact wnodes_ind hs hC (rel_true X) hl cap js _
    (foldInvoke_ind hs hC (rel_true X) j cap ls (fun l _ => hl b l) s (Grow.refl _))

/-- **A listener that is removed while an event is dispatched is not called by the rest of the dispatch**
    (lib.events.on.remove): in any state `s` of a dispatch in which the listener is gone, for example
    because a handler called its remove function, neither the remaining listeners `ls` of the target nor
    those of the remaining targets `js` of the phase add a call of it. -/
theorem removed_during {P : Prog} {n : Nat} {X : Env1} (hX : X.D = disp P n) (hP : X.P = P) (cap : Bool)
    (j b : Nat) (ls : List (Lis Hd)) (js : List Nat) {s : DS} {i : Nat} (hg : Gone i s.w) :
    callsOf i (js.foldl (wnode X cap) (ls.foldl (winvoke X j b cap) s)).w.trace = callsOf i s.w.trace :=
  ((rest_grow hX hP cap j b ls js s).gone i hg).2

/-! ## lib.events.on.order -/

/-- The nodes of the event path of a finished dispatch, from the target outwards. -/
def Disp.nodes (r : Disp) : List Nat := nodesOf r.path

/-- A call that sets the stop propagation flag. -/
def stops (P : Prog) (o : Obs) : Bool := stopsB (fxOf P) o.call

/-- **A bubble-phase listener added with `on` is called after the delegated handlers of the nodes between
    the event target and its target** (lib.events.on.order, event.delegate.managed-boundary). In every
    dispatch `r`, also one inside another, `m` is the call of a listener that was added without the option
    `capture`, to the node at the position `i` of the event path; every delegated handler `d` that is called
    after it is that of a node at a position `k` that is not before `i`: of the node itself or of one that
    contains it. So the calls of the delegated handlers of the nodes inside come before `m`, also when a
    native listener of the node stopped propagation before. -/
theorem on_order {P : Prog} {w : W} (h : WReach P w) {r : Disp} (hr : r ∈ w.done) {p q : List Obs} {m d : Obs}
    (hown : r.own = p ++ m :: q) (hm : m.call.kind = .managed) (hc : m.call.h.opts.capture = false)
    (hd : d ∈ q) (hk : d.call.kind = .delegated) {i k : Nat} (hi : r.nodes[i]? = some m.this)
    (hj : r.nodes[k]? = some d.this) : i ≤ k := by
  have hinv := reach_inv h
  obtain ⟨⟨E, hp, e1, _, _, e4⟩, hmem, _⟩ := hinv.done r hr
  have hom := hinv.trace.obs m (hmem m (by rw [hown]; simp)).1
  have hod := hinv.trace.obs d (hmem d (by rw [hown]; simp [hd])).1
  rw [hown, List.map_append, List.map_cons] at e4
  refine managed_before E hp r.e.bubbles {} e4.symm ⟨hm, by rw [(hom.reg hm).2]; exact hc⟩
    (List.mem_map_of_mem hd) hk ?_ ?_
  · rw [e1, ← hom.own (by rw [hm]; simp), ← hom.this]; exact hi
  · rw [e1, ← hod.this]; exact hj

/-! ## lib.events.on.stop -/

/-- **When a delegated handler stops propagation, no bubble-phase listener added with `on` to a node that
    contains its node is called** (lib.events.on.stop, event.delegate.stop-managed). `d` is the first call of
    the dispatch that stops propagation, and it is that of a delegated handler, so propagation was not
    stopped when the delegated handlers were run. Every call `m` of a listener that was added without the
    option `capture` is that of a listener of a node that does not contain the node of `d`: its position
    `i` is not after the position `k` of that node. -/
theorem on_stop {P : Prog} {w : W} (h : WReach P w) {r : Disp} (hr : r ∈ w.done) {m d : Obs}
    (hd : r.own.find? (stops P) = some d) (hk : d.call.kind = .delegated) (hmr : m ∈ r.own)
    (hm : m.call.kind = .managed) (hc : m.call.h.opts.capture = false) {i k : Nat}
    (hi : r.nodes[i]? = some m.this) (hj : r.nodes[k]? = some d.this) : i ≤ k := by
  have hinv := reach_inv h
  obtain ⟨⟨E, hp, e1, _, e3, e4⟩, hmem, _⟩ := hinv.done r hr
  have hom := hinv.trace.obs m (hmem m hmr).1
  have hod := hinv.trace.obs d (hmem d (List.mem_of_find?_eq_some hd)).1
  refine stop_ancestors E hp r.e.bubbles {} (d := d.call) ?_ hk (by rw [← e4]; exact List.mem_map_of_mem hmr)
    ⟨hm, by rw [(hom.reg hm).2]; exact hc⟩ ?_ ?_
  · rw [← e4, List.find?_map, e3]
    have : (stopsB (fxOf P) ∘ fun o : Obs => o.call) = stops P := rfl
    rw [this, hd]; rfl
  · rw [e1, ← hom.own (by rw [hm]; simp), ← hom.this]; exact hi
  · rw [e1, ← hod.this]; exact hj

/-- **When a delegated handler of a descendant stops propagation, a bubble-phase listener added with `on`
    to an ancestor is not called, unless propagation was already stopped when the delegated handlers were run
    on behalf of that listener** (lib.events.on.stop): for every delegated handler `d` of the dispatch that
    stops propagation, not only the first, and every call `m` of such a listener whose node contains that
    of `d` (`k < i`), `d` was run by a listener of the node of `m`, and a call `s` before `d`, which is not of
    a delegated handler, had already stopped propagation; if `s` is of the bubble phase, it is of a listener
    of that same node. `on_stop_excepted` says that `m` is called then. -/
theorem on_stop_only {P : Prog} {w : W} (h : WReach P w) {r : Disp} (hr : r ∈ w.done) {m d : Obs}
    (hdr : d ∈ r.own) (hs : stops P d = true) (hk : d.call.kind = .delegated) (hmr : m ∈ r.own)
    (hm : m.call.kind = .managed) (hc : m.call.h.opts.capture = false) {i k : Nat}
    (hi : r.nodes[i]? = some m.this) (hj : r.nodes[k]? = some d.this) (hik : k < i) :
    d.call.at_ = m.this ∧ ∃ s ∈ r.own, stops P s = true ∧ s.call.kind ≠ .delegated ∧
      (∃ p q, r.own.map (·.call) = p ++ s.call :: q ∧ d.call ∈ q) ∧
      (s.call.capture = false → s.call.at_ = m.this) := by
  have hinv := reach_inv h
  obtain ⟨⟨E, hp, e1, _, e3, e4⟩, hmem, _⟩ := hinv.done r hr
  have hom := hinv.trace.obs m (hmem m hmr).1
  have hod := hinv.trace.obs d (hmem d hdr).1
  have hmt : m.this = m.call.at_ := by rw [hom.this, hom.own (by rw [hm]; simp)]
  have hst : ∀ o : Obs, stopsB E.fx o.call = stops P o := fun o => by rw [e3]; rfl
  obtain ⟨h1, p, s, q, hlog, hdq, hss, hsk, hsa⟩ := stop_ancestors_only E hp r.e.bubbles {}
    (c := m.call) (d := d.call) (by rw [← e4]; exact List.mem_map_of_mem hdr) (by rw [hst]; exact hs) hk
    (by rw [← e4]; exact List.mem_map_of_mem hmr) ⟨hm, by rw [(hom.reg hm).2]; exact hc⟩
    (i := i) (k := k) (by rw [e1, ← hmt]; exact hi) (by rw [e1, ← hod.this]; exact hj) hik
  have hsm : s ∈ r.own.map (·.call) := by rw [e4, hlog]; simp
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hsm
  exact ⟨h1.trans hmt.symm, o, ho, by rw [← hst]; exact hss, hsk, ⟨p, q, by rw [e4, hlog], hdq⟩,
    fun hc' => (hsa hc').trans hmt.symm⟩

/-- The state `s` is reached in the bubble phase of a dispatch when the DOM has invoked the listeners `l1` of
    the target `b`, the entry `j` of the path, and `l` is next; `l2` are the listeners after it, `js` the
    entries after `j`. The event came to `b`: propagation was not stopped at an inner node, and
    `stopImmediatePropagation()` was not called. -/
structure Turn (X : Env1) (bubbles : Bool) (w : W) (j b : Nat) (l1 : List (Lis Hd)) (l : Lis Hd)
    (l2 : List (Lis Hd)) (js : List Nat) (s : DS) : Prop where
  entry : (nodesOf X.E.path)[j]? = some b
  split : ∃ js0, bubbleEntries X.E.path bubbles = js0 ++ j :: js ∧
    let s0 := js0.foldl (wnode X false) (wcapture X w)
    s0.base.stop = false ∧ (s0.w.doc.nd b).listeners = l1 ++ l :: l2 ∧
      s = l1.foldl (winvoke X j b false) s0
  imm : s.base.imm = false

theorem nodeWith_keeps {Q : St Hd → Prop} (E : Env Hd) (cap : Bool) (ls : Nat → List (Lis Hd))
    (hQ : ∀ {j b : Nat}, (nodesOf E.path)[j]? = some b → ∀ st l, Q st → Q (invokeI E j b cap st l)) :
    ∀ (js : List Nat) (st : St Hd), Q st → Q (js.foldl (nodeWith E cap ls) st)
  | [], _, h => h
  | j :: js, st, h => by
    refine nodeWith_keeps E cap ls hQ js _ ?_
    unfold nodeWith
    split
    · exact h
    · split
      · rename_i e he
        exact fold_keeps E cap (fun st l => hQ (node_at he) st l) _ _ h
      · exact h

/-- A property of `Pkg12Events01.St` that each listener keeps holds in every state of a dispatch. -/
theorem wnodes_keeps {Q : St Hd → Prop} (X : Env1) (cap : Bool)
    (hQ : ∀ {j b : Nat}, (nodesOf X.E.path)[j]? = some b → ∀ st l, Q st → Q (invokeI X.E j b cap st l))
    (js : List Nat) (hn : js.Nodup) (s : DS) (h : Q s.base) : Q (js.foldl (wnode X cap) s).base := by
  obtain ⟨ls, _, e⟩ := wnodes_base X cap js s hn
  rw [e]; exact nodeWith_keeps X.E cap ls hQ js _ h

/-- The listeners of a target to which the event comes. -/
theorem wnode_of {X : Env1} {cap : Bool} {s : DS} {j b : Nat} (hj : (nodesOf X.E.path)[j]? = some b)
    (hs : s.base.stop = false) : wnode X cap s j = (s.w.doc.nd b).listeners.foldl (winvoke X j b cap) s := by
  obtain ⟨en, he, hb⟩ : ∃ e, X.E.path[j]? = some e ∧ e.node = b := by simpa [nodesOf] using hj
  unfold wnode
  rw [hs, he]
  simp only [Bool.false_eq_true, ite_false, hb]

/-- The rest of a dispatch only adds calls. -/
theorem own_grow {X : Env1} (hC : KeepsCtx X.D) (cap : Bool) (j b : Nat) (ls : List (Lis Hd)) (js : List Nat)
    (s : DS) : ∃ post, (js.foldl (wnode X cap) (ls.foldl (winvoke X j b cap) s)).own = s.own ++ post := by
  have hc : ∀ (p : Bool) t a c (s' : DS), (∃ post, s'.own = s.own ++ post) →
      ∃ post, (userCall X p t a c s').own = s.own ++ post := by
    rintro p t a c s' ⟨post, e⟩
    exact ⟨post ++ [_], by simp only [userCall, e, List.append_assoc]; rfl⟩
  have hs : Slack fun s' : DS => ∃ post, s'.own = s.own ++ post := ⟨fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩
  have hl : ∀ b l, LisStep X b l (fun _ _ => True) fun s' : DS => ∃ post, s'.own = s.own ++ post := fun b l =>
    ⟨fun _ _ _ _ _ hq => hc _ _ _ _ _ hq, fun _ _ hq => hq, fun _ _ _ _ _ _ _ hq _ _ _ _ => hc _ _ _ _ _ hq⟩
  exact wnodes_ind hs hC (rel_true X) hl cap js _
    (foldInvoke_ind hs hC (rel_true X) j cap ls (fun l _ => hl b l) s ⟨[], by simp⟩)

/-- **After an earlier listener of the same node stopped propagation, the listener added with `on` is
    called, also when a delegated handler of a descendant stops too** (lib.events.on.stop, the exception).
    `Turn`: the dispatch comes to the listener `l`, which is still there; propagation is stopped, and the
    first call that stopped it is that of a listener (not of a delegated handler), so of one of the node.
    Then the calls that the dispatch adds are `R`, at most one delegated handler of a node inside, and
    next that of the handler of `l`, unless the delegated handler threw. -/
theorem on_stop_excepted {P : Prog} {w : W} (h : WReach P w) (n : Nat) (e : Ev) {j b : Nat}
    {l1 l2 : List (Lis Hd)} {g : Hd} {js : List Nat} {s : DS}
    (ht : Turn (envOf (disp P n) P e w) e.bubbles w j b l1 (.managed e.type false g) l2 js s)
    (hpr : .managed e.type false g ∈ (s.w.doc.nd b).listeners) (hst : s.base.stop = true)
    (hfirst : ∀ d, s.own.find? (stops P) = some d → d.call.kind ≠ .delegated) :
    ∃ (R : List (Call Hd)) (post : List Obs), R.length ≤ 1 ∧ (∀ d ∈ R, d.kind = .delegated) ∧
      (wrun (envOf (disp P n) P e w) e.bubbles w).own.map (·.call) = s.own.map (·.call) ++ (R ++
        if R.any (throwsB (fxOf P)) then [] else [⟨g, b, b, .managed, false⟩]) ++ post.map (·.call) := by
  let X := envOf (disp P n) P e w
  have hinv := reach_inv h
  have hC : KeepsCtx X.D := disp_ctx P n
  have hTr : KeepsTrace X.D := fun e w => (disp_grow P n e w).trace
  have hpath : PathOK X.E.path := eventPath_ok hinv.lis.doc e.composed e.target
  obtain ⟨js0, hsplit, hgo, hlis, hs⟩ := ht.split
  have hbn : (bubbleEntries X.E.path e.bubbles).Nodup := List.nodup_range.sublist List.filter_sublist
  have hn0 : js0.Nodup := (hsplit ▸ hbn).sublist (List.sublist_append_left _ _)
  -- the calls and the state of `Pkg12Events01`
  have hown : ∀ (b : Nat) l, LisStep X b l (fun _ _ => True) (OwnOK X) := fun b l =>
    ⟨fun s x h _ _ hq => userCall_ownOK hTr hq, fun s _ hq => ⟨hq.log, fun o ho => by
      rw [dropOnce_trace]; exact hq.mem o ho, hq.canceled⟩, fun _ s c _ _ _ _ hq _ _ _ _ => userCall_ownOK hTr hq⟩
  have hok0 : OwnOK X (wcapture X w) := wnodes_ind (ownOK_slack X) hC (rel_true X) hown true _ _
    ⟨rfl, by simp [startOf], by simp [startOf]⟩
  have hok : OwnOK X s := by
    rw [hs]
    exact foldInvoke_ind (ownOK_slack X) hC (rel_true X) j false l1 (fun l _ => hown b l) _
      (wnodes_ind (ownOK_slack X) hC (rel_true X) hown false js0 _ hok0)
  have hok' : OwnOK X (winvoke X j b false s (.managed e.type false g)) :=
    winvoke_ind (ownOK_slack X) hC (rel_true X) j false _ (hown b _) s hok
  -- what the slot says
  let Q : St Hd → Prop := fun st => Flags X.E st ∧ (∀ y, StoppedFor X.E st.log y → st.stoppedAt = some y) ∧
    ∀ y, st.stoppedAt = some y → StoppedFor X.E st.log y
  have hQ : ∀ (cap : Bool) {j b : Nat}, (nodesOf X.E.path)[j]? = some b → ∀ st l, Q st →
      Q (invokeI X.E j b cap st l) := by
    intro cap j b hj st l ⟨a1, a2, a3⟩
    obtain ⟨b1, b2⟩ := invokeI_stopper X.E hpath hj cap st l a1 a2
    exact ⟨invokeI_flags X.E hpath hj cap st l a1, b1, b2 a3⟩
  have hq : Q s.base := by
    have h0 : Q (startOf w).base := by
      refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
      · rintro y ⟨d, hd, _⟩; cases hd
      · intro y hy; cases hy
    have h1 := wnodes_keeps X true (hQ true) (List.range X.E.path.length).reverse ((List.reverse_perm _).nodup_iff.mpr List.nodup_range) _ h0
    have h2 := wnodes_keeps X false (hQ false) js0 hn0 _ h1
    obtain ⟨ls, _, e'⟩ := foldInvoke_base X j b false l1 (js0.foldl (wnode X false) (wcapture X w))
    rw [hs, e']
    exact fold_keeps X.E false (hQ false ht.entry) ls _ h2
  have hns : ¬ (s.base.stop = true ∧ s.base.stoppedAt = some b) := by
    rintro ⟨_, hsa⟩
    obtain ⟨d, hd, hk, _⟩ := hq.2.2 b hsa
    rw [← hok.log, List.find?_map] at hd
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact hfirst o ho hk
  -- the listener is invoked
  have hinvk : (winvoke X j b false s (.managed e.type false g)).base =
      invokeI X.E j b false s.base (.managed e.type false g) := by
    have hph : forPhase X.E.type false (.managed e.type false g) = true := by
      simp [forPhase, X, envOf, Doc.env]
    rcases winvoke_cases X j b false s (.managed e.type false g) with ⟨_, k | k | k⟩ | ⟨_, _, _, k⟩
    · rw [ht.imm] at k; cases k
    · rw [hph] at k; cases k
    · rw [present_iff.mpr hpr] at k; cases k
    · rw [k, wcallback_base X j b _ false b _ _ hph]
      simp [invokeI, ht.imm]
  obtain ⟨k, _, _, _, _, hlog, _⟩ := invokeI_managed X.E hpath ht.entry s.base g ht.imm hns
  have hlog' : (winvoke X j b false s (.managed e.type false g)).base.log = _ := (congrArg St.log hinvk).trans hlog
  rw [← hok'.log, ← hok.log, hst] at hlog'
  -- the rest of the dispatch
  have hrun : wrun X e.bubbles w = js.foldl (wnode X false) (l2.foldl (winvoke X j b false)
      (winvoke X j b false s (.managed e.type false g))) := by
    unfold wrun
    rw [hsplit, List.foldl_append, List.foldl_cons]
    congr 1
    rw [wnode_of ht.entry hgo, hlis, List.foldl_append, List.foldl_cons, ← hs]
  obtain ⟨post, hpost⟩ := own_grow hC false j b l2 js (winvoke X j b false s (.managed e.type false g))
  refine ⟨walkCalls X.E (tgtAt X.E.path j) b true (seg X.E.path k j), post, ?_,
    fun d hd => (mem_walkCalls hd).2.1, ?_⟩
  · unfold walkCalls
    simp only [ite_true]
    generalize seg X.E.path k j = xs
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rcases Pkg12Events02.delCall_one X.E (tgtAt X.E.path j) b x with e | ⟨c, e⟩ <;> rw [e] <;> simp
  · show (wrun X e.bubbles w).own.map _ = _
    rw [hrun, hpost, List.map_append, hlog']
    simp only [Bool.not_true, Bool.false_and, Bool.or_false]
    rfl

/-! ## lib.events.on.options -/

/-- **With the option `once`, the handler is called at most once** (lib.events.on.options): `r` is a call of
    `on` with `once: true`; the whole trace, with all dispatches, those inside handlers included, has at
    most one call of its listener, and after that call no target has the listener. -/
theorem on_once {P : Prog} {w : W} (h : WReach P w) {r : Reg} (hr : r ∈ w.regs) (ho : r.opts.once = true) :
    (w.trace.filter fun o => o.call.kind == .managed && o.call.h.uid == r.uid).length ≤ 1 ∧
    ∀ o ∈ w.trace, o.call.kind = .managed → o.call.h.uid = r.uid → Gone r.uid w := by
  have hinv := reach_inv h
  have key : ∀ o ∈ w.trace, o.call.kind = .managed → o.call.h.uid = r.uid →
      (callsOf r.uid w.trace).length ≤ 1 ∧ Gone r.uid w := by
    intro o hm hk hu
    have := hinv.lis.regUniq _ ((hinv.trace.obs o hm).reg hk).1 r hr hu
    rw [← hu]
    exact hinv.trace.count o hm (by rw [hk]; simp) (by
      have h1 : o.call.h.opts = r.opts := by rw [← this]; rfl
      rw [h1]; exact ho)
  refine ⟨?_, fun o hm hk hu => (key o hm hk hu).2⟩
  cases hl : w.trace.filter fun o => o.call.kind == .managed && o.call.h.uid == r.uid with
  | nil => simp
  | cons o os =>
    have hm : o ∈ w.trace.filter fun o => o.call.kind == .managed && o.call.h.uid == r.uid := by rw [hl]; simp
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
    rw [← hl]
    refine Nat.le_trans (List.Sublist.length_le ?_) (key o hm.1 hm.2.1 hm.2.2).1
    have e : (w.trace.filter fun o => o.call.kind == .managed && o.call.h.uid == r.uid) =
        (callsOf r.uid w.trace).filter fun o => o.call.kind == .managed && o.call.h.uid == r.uid := by
      unfold callsOf
      rw [List.filter_filter]
      congr 1; funext x
      cases x.call.kind <;> simp
    rw [e]; exact List.filter_sublist

/-- **Aborting the signal removes the listeners that were added with it** (lib.events.on.options): for every
    call `r` of `on` with the option `signal: a`, no target has the listener after `a` is aborted, and no
    later step of the program calls it. -/
theorem on_signal {P : Prog} {w : W} (h : WReach P w) {r : Reg} (hr : r ∈ w.regs) {a : Nat}
    (ha : r.opts.signal = some a) : Gone r.uid (abort w a) ∧
      ∀ os, callsOf r.uid (wsteps P (abort w a) os).trace = callsOf r.uid w.trace := by
  have hinv := reach_inv h
  have hg : Gone r.uid (abort w a) := by
    rw [gone_iff]
    refine ⟨hinv.lis.regNext r hr, fun y l hl hu => ?_⟩
    simp only [abort, own_drop, List.mem_filter] at hl
    obtain ⟨h1, h2⟩ := hl
    cases l with
    | root t => simp [uidOf] at hu
    | native t c g =>
      simp only [uidOf, Option.some.injEq] at hu
      exact hinv.lis.natReg y t c g h1 r hr hu.symm
    | managed t c g =>
      simp only [uidOf, Option.some.injEq] at hu
      have he := hinv.lis.regUniq _ (hinv.lis.reg y t c g h1) r hr hu
      subst he
      simp only [regOf] at ha
      simp [hasSignal, optsOf, ha] at h2
  exact ⟨hg, fun os => ((steps_grow os ((inv_closed P).abort w a hinv)).gone _ hg).2⟩

/-- **With a signal that is already aborted, `on` adds no listener** (lib.events.on.options), and the handler
    is never called by it. -/
theorem on_signal_aborted {P : Prog} {w : W} (h : WReach P w) (x : Nat) (t : String) (f : Nat) {o : Opts}
    {a : Nat} (ho : o.signal = some a) (ha : a ∈ w.aborted) :
    (on w x t f o).doc = w.doc ∧ ∀ os, callsOf w.next (wsteps P (on w x t f o) os).trace = [] := by
  have hinv := reach_inv h
  have hd : addEventListener w true x t f o = w := by
    rcases addEventListener_cases w true x t f o with ⟨e, _⟩ | ⟨hs, _⟩
    · exact e
    · rw [ho] at hs; simp [ha] at hs
  have hdoc : (on w x t f o).doc = w.doc := by unfold on; rw [hd]
  have htr : (on w x t f o).trace = w.trace := (addEventListener_trace w true x t f o).1
  refine ⟨hdoc, fun os => ?_⟩
  have hg : Gone w.next (on w x t f o) := gone_iff.mpr ⟨Nat.lt_succ_self _, fun y l hl hu => by
    rw [hdoc] at hl; exact Nat.lt_irrefl _ (hinv.lis.next y l hl _ hu)⟩
  rw [((steps_grow os ((inv_closed P).on w x t f o hinv)).gone _ hg).2, htr]
  exact hinv.trace.fresh (Nat.le_refl _)

/-- **`preventDefault()` has no effect in a handler that was added with `passive: true`**
    (lib.events.on.options). In every dispatch, `event.defaultPrevented` is true at the end exactly if the
    event is cancelable and a function that calls `preventDefault()` was called by a listener that is not
    passive; and a listener added with `on` is passive if the option is true, not passive if it is false,
    and as the default of the DOM says if it is absent. -/
theorem on_passive {P : Prog} {w : W} (h : WReach P w) {r : Disp} (hr : r ∈ w.done) :
    (r.canceled = true ↔ r.e.cancelable = true ∧ ∃ o ∈ r.own, P.prevents o.call.h.fn = true ∧ o.passive = false) ∧
    ∀ o ∈ r.own, o.call.kind = .managed →
      o.passive = o.call.h.opts.passive.getD (defaultPassive P.top o.this r.e.type) := by
  have hinv := reach_inv h
  obtain ⟨_, hmem, hc⟩ := hinv.done r hr
  refine ⟨by rw [hc]; simp, fun o ho hk => ?_⟩
  have hob := hinv.trace.obs o (hmem o ho).1
  have hnd : o.call.kind ≠ .delegated := by rw [hk]; simp
  rw [hob.passive hnd, (hmem o ho).2.2, hob.this, hob.own hnd]

/-! ## lib.events.on.untracked -/

/-- **A handler added with `on` is called with no active reaction and no active effect**
    (lib.events.on.untracked), whenever the event is dispatched: by code outside any reaction, by an effect
    that runs, or by another handler. The same holds for delegated handlers. -/
theorem on_untracked {P : Prog} {w : W} (h : WReach P w) {o : Obs} (ho : o ∈ w.trace)
    (hk : o.call.kind = .managed ∨ o.call.kind = .delegated) : o.reaction = false ∧ o.effect = false :=
  ((reach_inv h).trace.obs o ho).quiet (by rcases hk with hk | hk <;> rw [hk] <;> simp)

/-- **The listener leaves ActiveReaction, with exactly the reads that it had recorded, and ActiveEffect as
    they were** (lib.events.on.untracked), in any state of a dispatch, whatever its handler does, and also
    when it throws. -/
theorem on_context (X : Env1) (j b : Nat) (cap : Bool) (s : DS) (t : String) (c : Bool) (h : Hd) :
    (winvoke X j b cap s (.managed t c h)).w.act = s.w.act ∧
      (winvoke X j b cap s (.managed t c h)).w.aeff = s.w.aeff := by
  rcases winvoke_cases X j b cap s (.managed t c h) with ⟨e, _⟩ | ⟨_, _, _, e⟩ <;> rw [e]
  · exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := wcallback_ctx X j b (.managed t c h) b [X.ev]
      { s with w := dropOnce s.w b (.managed t c h) } (by simp)
    obtain ⟨d1, d2⟩ := dropOnce_ctx s.w b (.managed t c h)
    exact ⟨h1.trans d1, h2.trans d2⟩

/-- A native listener was called in the dispatch. -/
def CalledNative (s : DS) : Prop := ∃ o ∈ s.own, o.call.kind = .native

/-- **A dispatch records no read in the reaction that runs, unless it calls a listener that was added with
    `addEventListener`** (lib.events.on.untracked): the handlers added with `on` and the delegated ones
    record nothing. -/
theorem dispatch_reads (P : Prog) (n : Nat) (e : Ev) (w : W) :
    CalledNative (wrun (envOf (disp P n) P e w) e.bubbles w) ∨
      (disp P (n + 1) e w).act = w.act ∧ (disp P (n + 1) e w).aeff = w.aeff := by
  let X := envOf (disp P n) P e w
  have hC : KeepsCtx X.D := disp_ctx P n
  let Q : DS → Prop := fun s => CalledNative s ∨ s.w.act = w.act ∧ s.w.aeff = w.aeff
  have hcall : ∀ (p : Bool) t a c s, CalledNative s → CalledNative (userCall X p t a c s) :=
    fun _ _ _ _ _ ⟨o, ho, hk⟩ => ⟨o, List.mem_append_left _ ho, hk⟩
  have hinv : ∀ (j b : Nat) (cap : Bool) l s, Q s → Q (winvoke X j b cap s l) := by
    intro j b cap l s hq
    rcases hq with hq | hq
    · exact .inl (winvoke_ind (T := fun _ _ => True) ⟨fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩ hC (rel_true X) j cap l
        ⟨fun _ _ _ _ _ hq => hcall _ _ _ _ _ hq, fun _ _ hq => hq,
          fun _ _ _ _ _ _ _ hq _ _ _ _ => hcall _ _ _ _ _ hq⟩ s hq)
    · rcases winvoke_cases X j b cap s l with ⟨e, _⟩ | ⟨_, _, _, e⟩ <;> rw [e]
      · exact .inr hq
      · cases l with
        | native t c g =>
          exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
        | managed t c g =>
          obtain ⟨h1, h2⟩ := wcallback_ctx X j b (.managed t c g) b [X.ev]
            { s with w := dropOnce s.w b (.managed t c g) } (by simp)
          obtain ⟨d1, d2⟩ := dropOnce_ctx s.w b (.managed t c g)
          exact .inr ⟨h1.trans (d1.trans hq.1), h2.trans (d2.trans hq.2)⟩
        | root t =>
          obtain ⟨h1, h2⟩ := wcallback_ctx X j b (.root t) b [X.ev]
            { s with w := dropOnce s.w b (.root t) } (by simp)
          obtain ⟨d1, d2⟩ := dropOnce_ctx s.w b (.root t)
          exact .inr ⟨h1.trans (d1.trans hq.1), h2.trans (d2.trans hq.2)⟩
  have hfold : ∀ (j b : Nat) (cap : Bool) (ls : List (Lis Hd)) s, Q s → Q (ls.foldl (winvoke X j b cap) s) := by
    intro j b cap ls
    induction ls with
    | nil => exact fun _ h => h
    | cons l ls ih => exact fun s h => ih _ (hinv j b cap l s h)
  have hnode : ∀ (cap : Bool) (js : List Nat) s, Q s → Q (js.foldl (wnode X cap) s) := by
    intro cap js
    induction js with
    | nil => exact fun _ h => h
    | cons j js ih =>
      intro s h
      refine ih _ ?_
      unfold wnode
      split
      · exact h
      · split
        · exact hfold _ _ _ _ _ h
        · exact h
  exact hnode false _ _ (hnode true _ _ (.inr ⟨rfl, rfl⟩))

theorem acts_append (D : Ev → W → W) : ∀ (as bs : List Act) (w : W),
    acts D (as ++ bs) w = acts D bs (acts D as w)
  | [], _, _ => rfl
  | a :: as, bs, w => by cases a <;> exact acts_append D as bs _

theorem acts_reads (D : Ev → W → W) : ∀ (ss : List Nat) (w : W) (rs : List Nat), w.act = some rs →
    (acts D (ss.map .get) w).act = some (rs ++ ss)
  | [], w, rs, h => by simpa [acts] using h
  | s :: ss, w, rs, h => by
    have := acts_reads D ss (getSig w s) (rs ++ [s]) (by simp [getSig, h])
    simpa [acts] using this

/-- **The signals that the handler reads do not become dependencies of an effect that dispatches the event**
    (lib.events.on.untracked): the effect reads the signals `ss`, dispatches `e`, and reads the signals `ts`.
    Its dependencies are `ss` and `ts`, whatever the handlers read, dispatch, add and remove, unless the
    dispatch calls a listener that was added with `addEventListener`. `v` is the world in which the event is
    dispatched. -/
theorem effect_reads (P : Prog) (n : Nat) (e : Ev) (ss ts : List Nat) (w : W) :
    let v := acts (disp P (n + 1)) (ss.map .get) { w with act := some [], aeff := true }
    CalledNative (wrun (envOf (disp P n) P e v) e.bubbles v) ∨
      (runBody (disp P (n + 1)) (ss.map .get ++ .dispatch e :: ts.map .get) w).2 = ss ++ ts := by
  intro v
  refine (dispatch_reads P n e v).imp id fun h => ?_
  have hv : v.act = some ss := by
    have := acts_reads (disp P (n + 1)) ss { w with act := some [], aeff := true } [] rfl
    simpa using this
  have h2 := acts_reads (disp P (n + 1)) ts (disp P (n + 1) e v) ss (h.1.trans hv)
  simp only [runBody, acts_append]
  show (acts (disp P (n + 1)) (ts.map .get) (disp P (n + 1) e v)).act.getD [] = _
  rw [h2]; rfl

end SvelteRender.Pkg21StdlibMotion13
