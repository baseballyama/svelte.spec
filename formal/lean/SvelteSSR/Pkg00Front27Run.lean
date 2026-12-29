/-
  Annex D.7 (SvelteSSR), work package 00-front-27: whole runs of any component of the joined language on the client
  (conformance.runtime.client).

  Every operation of `opZ` keeps the machine good (`opZ_ok`), and a change always has a batch (`opZ_live`). So after a `flushSync()` that
  returns and throws nothing the component is settled, whatever constructs it has (`client_all_z`): the document is the view of what the source
  means for the current values, with what the user gave to the elements. `client_event_z` says what a dispatch does (`Did`, `WayZ`),
  `client_write_z` a write from outside, `client_mount_z` and `client_unmount_z` the two ends, `event_error_z` where the exception
  of a handler goes, and `client_batches_z` and `batch_order_z` when user effects run and what they see.
-/
import SvelteSSR.Pkg00Front25Source
import SvelteSSR.Pkg00Front26Keep
import SvelteSSR.Pkg00Front26Mean
import SvelteSSR.Pkg00Front27

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (Evt sub El Key Station Fields StY stations fieldsOf passiveTypes seenEvs logEv cliL propsL stampL bare rows_bare
  good_inDoc rows_mark page_plain)
open SvelteSSR.Pkg00Front26 (W WOk Halt OpE Bnd bnds callE reset guardL guardK thrown Live callE_ok callE_b callE_acts reset_ok reveal_b op_okE op_live
  begin_ok begin_live flushSync flushSync_ok flushSync_live told write_source reveal catches catches_ok after after_ok)

set_option autoImplicit false

variable {t : Tm}

/-! ## Handlers and dispatches keep the machine good -/

/-- There is a batch, or nothing in the tree waits for one. -/
def Busy (w : W) : Prop := w.batch = true ∨ w.t.waits = false

theorem act_ok (a : CAct) {w : W} (h : WOk true t w) : WOk true t (act a w).1 := by
  unfold act alone; split
  · show WOk true t (resetH _ { w with evs := [] })
    unfold resetH; split
    · exact h
    · exact reset_ok (t := t) _ (w := { w with evs := [] }) h
  · exact callE_ok (t := t) [a] (w := { w with evs := [] }) h

/-- `reset()` changes the tree only with a batch. -/
theorem reset_b' (b : Bnd) (w : W) : (reset b w).batch = true ∨ ((reset b w).batch = w.batch ∧ (reset b w).t = w.t) := by
  unfold reset Pkg00Front26.reset1; split
  · dsimp only
    split
    · exact .inl (by simp)
    · exact .inl (Pkg00Front26.show1_b (fun _ _ _ _ h => Pkg00Front26.absorb_b _ _ _ _ _ _ h) _ _ _ _ _)
  · exact .inr ⟨rfl, rfl⟩

theorem act_busy (a : CAct) {w : W} (h : Busy w) : Busy (act a w).1 := by
  unfold act alone; split
  · rename_i b _
    show Busy (resetH b { w with evs := [] })
    unfold resetH; split
    · exact h
    rcases reset_b' b { w with evs := [] } with g | ⟨g1, g2⟩
    · exact .inl g
    · unfold Busy; rw [g1, g2]; exact h
  · show Busy (callE [a] { w with evs := [] }).1
    rcases callE_b [a] { w with evs := [] } with g | ⟨g1, g2⟩
    · exact .inl g
    · unfold Busy; rw [g1, g2]; exact h

theorem syncH_ok {w : W} (h : WOk true t w) : WOk true t (syncH w) := by
  unfold syncH; dsimp only; split
  · exact Pkg00Front26.ens_ok (flushSync_ok 100 h).1
  · exact (flushSync_ok 100 h).1

theorem syncH_busy {w : W} (h : WOk true t w) (hb : Busy w) : Busy (syncH w) := by
  unfold syncH; dsimp only; split
  · exact .inl (by simp)
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
    exact flushSync_live 100 h (fun _ _ => hb) hn.1 hn.2

/-- What a property of the machine needs so that every handler and dispatch keeps it. -/
structure Kept (P : W → Prop) : Prop where
  act : ∀ a w, P w → P (act a w).1
  free : ∀ w : W, P w → P { w with halt := none }
  hold : ∀ b v w, P w → P (hold b v w).1
  sync : ∀ w, P w → P (alone syncH w).1

theorem kept_ok : Kept (WOk true t) := ⟨fun a _ h => act_ok a h, fun _ h => h, fun b v w h =>
  Pkg00Front26.ens_ok (catches_ok (t := t) (by simp) (after_ok false (by simp)) w.t [] none b v (w := { w with evs := [] }) h), fun w h => syncH_ok (w := { w with evs := [] }) h⟩

theorem kept_busy : Kept (fun w => WOk true t w ∧ Busy w) := ⟨fun a w h => ⟨act_ok a h.1, act_busy a h.2⟩, fun _ h => h, fun b v w h => ⟨kept_ok.hold b v w h.1, .inl (by
  show (catches (after false .out) .out w.t [] none b v { w with evs := [] }).ensure.batch = true
  simp)⟩, fun w h => ⟨kept_ok.sync w h.1, syncH_busy (w := { w with evs := [] }) h.1 h.2⟩⟩

theorem caught_kept {P : W → Prop} (hP : Kept P) {o : OutZ} (h : P o.w) : P o.caught.w := by
  unfold OutZ.caught; split
  · exact hP.free _ h
  · exact h

theorem execZ_kept {P : W → Prop} (hP : Kept P) (F : Bool → Nat → Val) (pas : Bool) : ∀ (as : List CAct) (k : Nat) (q : Evt) (w : W), P w →
    P (execZ F pas k as q w).w
  | [], k, _, _, h => by cases k <;> exact h
  | a :: as, k + 1, q, w, h => by cases a <;> (simp only [execZ]; exact execZ_kept hP F pas as _ q w h)
  | .skip :: as, 0, q, w, h => by rw [execZ]; exact execZ_kept hP F pas as 0 q w h
  | .set s e :: as, 0, q, w, h => by
    rw [execZ]
    split
    · exact caught_kept hP (hP.act _ _ h)
    · exact execZ_kept hP F pas as 0 q _ (hP.act _ _ h)
  | .log l e :: as, 0, q, w, h => by
    have h1 := hP.act (CAct.log l (sub (F q.prevented) e)) w h
    rw [execZ]
    split
    · dsimp only
      split
      · exact caught_kept hP (hP.sync _ h)
      · exact execZ_kept hP F pas as 0 q _ (hP.sync _ h)
    split
    · dsimp only
      split
      · split
        · rename_i b _
          have h2 := hP.hold b ‹Val› _ h1
          split
          · exact caught_kept hP h2
          · exact execZ_kept hP F pas as 0 q _ h2
        · split
          · exact execZ_kept hP F pas as 0 q _ h1
          · exact h1
      · exact execZ_kept hP F pas as 0 q _ h1
    · split <;> first | exact h1 | exact execZ_kept hP F pas as _ _ _ h1

theorem runHsZ_kept {P : W → Prop} (hP : Kept P) (F : Fields) (pas : Bool) (st : Station) : ∀ (fs : List (List CAct)) (a : AccZ), P a.w →
    P (runHsZ F pas st fs a).w
  | [], _, h => h
  | f :: fs, a, h => by
    simp only [runHsZ]; split
    · exact h
    · exact runHsZ_kept hP F pas st fs _ (execZ_kept hP _ _ f 0 _ _ h)

theorem runGsZ_kept {P : W → Prop} (hP : Kept P) (F : Fields) (pas : Bool) (ty : String) (st : Station) : ∀ (fs : List (Key × List CAct)) (a : AccZ), P a.w →
    P (runGsZ F pas ty st fs a).w
  | [], _, h => h
  | f :: fs, a, h => by
    simp only [runGsZ]; split
    · exact h
    · split
      · exact runGsZ_kept hP F pas ty st fs _ h
      · exact runGsZ_kept hP F pas ty st fs _ (execZ_kept hP _ _ f.2 0 _ _ h)

theorem runStsZ_kept {P : W → Prop} (hP : Kept P) (F : Fields) (pas : Bool) (ty : String) : ∀ (sts : List Station) (a : AccZ), P a.w → P (runStsZ F pas ty sts a).w
  | [], _, h => h
  | st :: sts, a, h => by
    simp only [runStsZ]; split
    · exact h
    · refine runStsZ_kept hP F pas ty sts _ ?_
      split
      · exact runGsZ_kept hP F pas ty st _ _ h
      · exact runHsZ_kept hP F pas st _ _ h

theorem fireZ_kept {P : W → Prop} (hP : Kept P) (z : StZ) (e : Event) (h : P { z.w with used := [] }) : P (fireZ z e).w := runStsZ_kept hP _ _ _ _ _ h

/-! ## Operations -/

@[simp] theorem next_w (z : StZ) (how : Sync) (w : W) (evs : List Ev) : (z.next how w evs).1.w = w := rfl

/-- The operations that are not an event do to the machine what those of package 00-front-26 do. -/
theorem opZ_old {o : OpZ} {o' : OpE} {how : Sync} (h : o.old = some (o', how)) (z : StZ) (hn : z.w.halt = none) :
    opZ o z = z.next how { o'.run { z.w with evs := [] } with evs := z.w.evs } (o'.run { z.w with evs := [] }).evs := by
  cases o <;> cases h <;> simp only [opZ, hn, Option.isSome_none, Bool.false_eq_true, ite_false, alone]

/-- **Every operation keeps the machine good**, also a dispatch in which handlers throw or call `reset()`, and one that ends with an exception. -/
theorem opZ_ok (o : OpZ) {z : StZ} (h : WOk true t z.w) : WOk true t (opZ o z).1.w := by
  cases hn : z.w.halt with
  | some x => unfold opZ; rw [hn]; exact h
  | none =>
    cases ho : o.old with
    | some x => rw [opZ_old ho z hn]; exact op_okE (t := t) x.1 (w := { z.w with evs := [] }) h
    | none =>
      unfold opZ; rw [hn]
      cases o <;> try cases ho
      all_goals
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        split
        · exact h
        · first | exact fireZ_kept kept_ok _ _ h | (rcases userZ_w z _ _ _ _ with e | e <;> rw [e] <;> exact fireZ_kept kept_ok (z.give _ _ _) _ h)

/-- **A change always has a batch**: after any operation that no exception left there is a batch, or nothing in the tree waits. -/
theorem opZ_live (o : OpZ) {z : StZ} (h : WOk true t z.w) (hl : Live z.w) : Live (opZ o z).1.w := by
  cases hn : z.w.halt with
  | some x => unfold opZ; rw [hn]; exact hl
  | none =>
    cases ho : o.old with
    | some x => rw [opZ_old ho z hn]; exact op_live (t := t) x.1 (w := { z.w with evs := [] }) h hl
    | none =>
      unfold opZ; rw [hn]
      cases o <;> try cases ho
      all_goals
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        split
        · exact hl
        · rename_i hd
          first
            | exact fun _ _ => (fireZ_kept (kept_busy (t := t)) _ _ ⟨h, hl hn (by simpa using hd)⟩).2
            | (intro _ _; rcases userZ_w z _ _ _ _ with e | e <;> rw [e] <;> exact (fireZ_kept (kept_busy (t := t)) (z.give _ _ _) _ ⟨h, hl hn (by simpa using hd)⟩).2)

theorem mountW_ok (hy : Bool) (h : Src) (q : App) : WOk true q.tm (mountW hy h q) := by
  obtain ⟨h1, _, h3⟩ := inst_ok (u := true) q.tm [] [] .empty wf_empty
  exact begin_ok hy _ _ (inv_sync ⟨h1.wf wf_empty, h3⟩)

/-- A state that a component reaches: after `mount`, or after `hydrate` (`hydrate_html_z`), and any operations: events with inputs of the user,
    writes, promises that settle, microtasks, flushes and `unmount`. -/
inductive ReachedZ (hy thr : Bool) (p : AppZ) : StZ → Prop
  | start : ReachedZ hy thr p (startZ (p.mount hy thr)).1
  | op {z : StZ} (o : OpZ) : ReachedZ hy thr p z → ReachedZ hy thr p (opZ o z).1

theorem reachedZ_ok {hy thr : Bool} {p : AppZ} {z : StZ} (h : ReachedZ hy thr p z) : WOk true (p.prog hy thr).lower.tm z.w ∧ Live z.w := by
  induction h with
  | start => exact ⟨mountW_ok hy _ _, begin_live hy _ _ _ _⟩
  | op o _ ih => exact ⟨opZ_ok o ih.1, opZ_live o ih.1 ih.2⟩

theorem reachedZ_ops {hy thr : Bool} {p : AppZ} : ∀ (os : List OpZ) {z : StZ}, ReachedZ hy thr p z → ReachedZ hy thr p (opsZ os z).1
  | [], _, h => h
  | o :: os, _, h => reachedZ_ops os (.op o h)

/-! ## After a flush -/

theorem flush_run {z : StZ} {k : Nat} (hn : (opZ (.flush k) z).1.w.halt = none) : z.w.halt = none ∧
    (opZ (.flush k) z).1.w = { flushSync k { z.w with evs := [] } with evs := z.w.evs } := by
  have h0 : z.w.halt = none := by
    cases h : z.w.halt with
    | none => rfl
    | some x => unfold opZ at hn; rw [h] at hn; exact h.symm.trans hn
  refine ⟨h0, ?_⟩
  rw [opZ_old (o := .flush k) rfl z h0, next_w]
  have : (OpE.op (.flush k)).run { z.w with evs := [] } = flushSync k { z.w with evs := [] } := by simp [OpE.run, h0]
  rw [this]

/-- The state after a flush that returned: no task, no batch, and the component is settled. -/
theorem settled_z {hy thr : Bool} {p : AppZ} {z : StZ} (h : ReachedZ hy thr p z) (k : Nat) (hd : (opZ (.flush k) z).1.w.dead = false)
    (hn : (opZ (.flush k) z).1.w.halt = none) : (opZ (.flush k) z).1.w.tasks = [] ∧ (opZ (.flush k) z).1.w.batch = false ∧
      Settled (p.prog hy thr).lower.tm (opZ (.flush k) z).1.w.S (opZ (.flush k) z).1.w.t ∧ (opZ (.flush k) z).1.w.t.waits = false := by
  obtain ⟨_, he⟩ := flush_run hn
  obtain ⟨h1, h2⟩ := reachedZ_ok h
  rw [he] at hd hn ⊢
  obtain ⟨g1, g2⟩ := flushSync_ok k (t := (p.prog hy thr).lower.tm) (w := { z.w with evs := [] }) h1
  obtain ⟨a, b⟩ := g2 hn
  have hw : (flushSync k { z.w with evs := [] }).t.waits = false := by
    rcases flushSync_live (t := (p.prog hy thr).lower.tm) k (w := { z.w with evs := [] }) h1 h2 hn hd with g | g
    · rw [b] at g; cases g
    · exact g
  exact ⟨a, b, settled_ok g1 hw, hw⟩

theorem raw_at (z : StZ) (hd : z.w.dead = false) : z.y.raw = liveL true z.w.t.dom := by
  simp only [StY.raw, StZ.y, hd, Bool.false_eq_true, ite_false]

theorem rows_at (z : StZ) (hd : z.w.dead = false) : z.y.rows = Pkg00Front25.Nd.rows [] 0 [] z.w.t := by
  simp only [StY.rows, StZ.y, hd, Bool.false_eq_true, ite_false]

/-- The nodes of the target, for a machine that shows what the source means. -/
theorem raw_of {p : AppX} {z : StZ} (hd : z.w.dead = false) (h : z.w.t.dom = (p.sem (seeA z.w.S)).dom) :
    z.y.raw = liveL true (p.sem (seeA z.w.S)).dom := by rw [raw_at z hd, h]

/-- **Any component of the joined language, after `flushSync()`** (conformance.runtime.client): a component with any constructs of the packages
    00-front-19 to 00-front-26 together is in some state that it reaches by any events, inputs of the user, writes, promises that settle and
    microtasks. If `flushSync()` returns and throws nothing, then no task and no batch is left; the children of the target and the properties
    of its elements are the views of what the source means for the current values (`AppX.sem` of the translated program), with what the user
    gave to the elements where that still holds; the effects are those of the source, each has run and has read nothing that changed since;
    and the elements with their handlers are those of the source, in document order, each below its ancestors. -/
theorem client_all_z {hy thr : Bool} {p : AppZ} {z : StZ} (h : ReachedZ hy thr p z) (k : Nat) (hd : (opZ (.flush k) z).1.w.dead = false)
    (hn : (opZ (.flush k) z).1.w.halt = none) :
    let z' := (opZ (.flush k) z).1
    let s := (p.prog hy thr).sem (seeA z'.w.S)
    (z'.w.tasks = [] ∧ z'.w.batch = false ∧ s.cur) ∧
      z'.y.body = cliL (stampL z'.y.ovsAt 0 (liveL true s.dom)) ∧ z'.y.props = propsL (stampL z'.y.ovsAt 0 (liveL true s.dom)) ∧
      (z'.w.t.ends.map (·.spec) = s.effs ∧ ∀ x ∈ z'.w.t.ends, x.ran = true ∧ Held z'.w.S x.x.deps) ∧
      z'.y.rows.map bare = s.hands [] := by
  obtain ⟨a, b, g, hw⟩ := settled_z h k hd hn
  have hi := (reachedZ_ok (.op (.flush k) h)).1
  generalize (opZ (.flush k) z).1 = z' at *
  obtain ⟨g1, g2, g3⟩ := settled_source g
  have hr := raw_of (p := p.prog hy thr) hd g1
  refine ⟨⟨a, b, g2⟩, by simp only [StY.body, StY.now, hr], by simp only [StY.props, StY.now, hr], ⟨g3, fun x hx => ⟨(g.ran x hx).1, (g.ran x hx).2.1⟩⟩, ?_⟩
  simp only [Nd.waits, Bool.or_eq_false_iff] at hw
  have hh := g.hands []
  rw [app_ok] at hh
  refine Eq.trans ?_ hh
  rw [rows_at z' hd]
  exact rows_bare _ [] 0 [] (good_inDoc _ _ _ _ hi.good hw.2)

/-! ## Mount, writes, unmount -/

/-- **`mount`** (conformance.runtime.client): if creation throws nothing and creates no `{#await}`, the target shows at once what the source means
    for the first values. In every other case the exceptions are taken and the promises heard before `mount` returns, and `client_all_z`
    speaks about the state after the next `flushSync()`. -/
theorem client_mount_z (thr : Bool) (p : AppZ) (hq : Pkg00Front26.loud (Pkg00Front22.inst (p.prog false thr).lower.tm [] [] .empty).evs = false) :
    let z := (startZ (p.mount false thr)).1
    let s := (p.prog false thr).sem (seeA z.w.S)
    z.y.body = cliL (liveL true s.dom) ∧ z.y.props = propsL (liveL true s.dom) := by
  intro z s
  obtain ⟨n, h1, h2, _⟩ := Pkg00Front22.client_mount (p.prog false thr)
  cases h1
  have key : ∀ w : W, Pkg00Front26.absorb false .out Pkg00Front26.deepest Pkg00Front26.bare none
      (Pkg00Front22.inst (p.prog false thr).lower.tm [] [] .empty).evs w = w.add (Pkg00Front22.inst (p.prog false thr).lower.tm [] [] .empty).evs :=
    Pkg00Front26.absorb_quiet .out 63 _ _ hq
  have hw : z.w = { ({ S := (Pkg00Front22.mountApp (p.prog false thr).lower).1.S, t := (Pkg00Front22.inst (p.prog false thr).lower.tm [] [] .empty).n : W }).ensure with evs := [] } := by
    show ({ p.mount false thr with evs := [] } : W) = _
    simp only [AppZ.mount, mountW, Pkg00Front26.begin, key, Bool.false_eq_true, ite_false]
    rfl
  have e1 : z.w.S = (Pkg00Front22.mountApp (p.prog false thr).lower).1.S := by
    rw [hw]; exact congrArg M.S (Pkg00Front26.ensure_m _)
  have e2 : z.w.t = (Pkg00Front22.inst (p.prog false thr).lower.tm [] [] .empty).n := by
    rw [hw]; exact congrArg M.t (Pkg00Front26.ensure_m _)
  have e3 : z.w.dead = false := by
    rw [hw]; unfold W.ensure; split
    · rfl
    · dsimp only; split <;> rfl
  have hr : z.y.raw = liveL true s.dom := raw_of e3 (by rw [e1, e2]; exact h2)
  have := page_plain (s := z.y) rfl
  rw [hr] at this
  exact this

/-- **A write from outside** (sec-internalset): the variable has the value, the others keep theirs, and the document, its elements and their handlers stay as
    they are until the next flush, for which there is now a batch. -/
theorem client_write_z {z : StZ} (hd : z.w.dead = false) (hn : z.w.halt = none) (x : Src) (v : Val) :
    let z' := (opZ (.write x v) z).1
    (z'.w.S.val (.get x)).v = v ∧ (∀ y, y ≠ x → z'.w.S.val (.get y) = z.w.S.val (.get y)) ∧ z'.y.raw = z.y.raw ∧ z'.y.rows = z.y.rows ∧
      z'.w.batch = true := by
  have he := opZ_old (o := .write x v) rfl z hn
  dsimp only
  rw [he]
  obtain ⟨a, b⟩ := write_source (w := { z.w with evs := [] }) hd hn x v
  have hr : (OpE.op (.write x v)).run { z.w with evs := [] } = ({ z.w with evs := [] } : W).ensure.put (Pkg00Front26.wr .out x v z.w.m) := by
    simp [OpE.run, hn, hd, W.m]
  have hd' : (({ z.w with evs := [] } : W).ensure.put (Pkg00Front26.wr .out x v z.w.m)).dead = false := by
    unfold W.ensure; split
    · exact hd
    · dsimp only; split <;> exact hd
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [hr, raw_at _ hd', raw_at z hd]
    exact congrArg (liveL true) (dom_map (same_mark _ _ _) _)
  · rw [hr, rows_at _ hd', rows_at z hd]
    exact rows_mark _ _ _ _ _ _ _
  · rw [hr]; simp

/-- **`unmount`** (conformance.runtime.client): after a flush that threw nothing it calls the teardown functions of all effects of the source for the
    current values, each once, in the order of the effect tree, and leaves nothing in the target and in `document.head`. `after` runs the statements of those that have some. -/
theorem client_unmount_z {hy thr : Bool} {p : AppZ} {z : StZ} (h : ReachedZ hy thr p z) (k : Nat) (hd : (opZ (.flush k) z).1.w.dead = false)
    (hn : (opZ (.flush k) z).1.w.halt = none) :
    let z' := (opZ (.flush k) z).1
    let u := opZ .unmount z'
    u.2 = (seenEvs z'.ups ((after false .out z'.w.t (Pkg00Front22.teardowns ((p.prog hy thr).sem (seeA z'.w.S)).effs) { z'.w with evs := [], dead := true }).evs.filter (!inner26 ·))).2 ∧
      u.1.y.body = [] ∧ u.1.y.props = [] ∧ u.1.y.head = [] ∧ u.1.w.batch = false := by
  obtain ⟨_, _, g, _⟩ := settled_z h k hd hn
  generalize (opZ (.flush k) z).1 = z' at *
  have h3 := (settled_source g).2.2
  have e : z'.w.t.stop = Pkg00Front22.teardowns ((p.prog hy thr).sem (seeA z'.w.S)).effs := by rw [stop_ends, ran_stop _ fun x hx => (g.ran x hx).1, h3]
  have hr : (OpE.op .unmount).run { z'.w with evs := [] } = { after false .out z'.w.t z'.w.t.stop { z'.w with evs := [], dead := true } with dead := true, batch := false } := by
    simp [OpE.run, hn, hd]
  dsimp only
  rw [opZ_old (o := .unmount) rfl z' hn, hr, e]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A component in which no teardown function has statements: the teardown functions only log. -/
theorem client_unmount_logs_z {hy thr : Bool} {p : AppZ} {z : StZ} (h : ReachedZ hy thr p z) (k : Nat) (hd : (opZ (.flush k) z).1.w.dead = false)
    (hn : (opZ (.flush k) z).1.w.halt = none) (hq : Pkg00Front26.loud (Pkg00Front22.teardowns ((p.prog hy thr).sem (seeA (opZ (.flush k) z).1.w.S)).effs) = false) :
    (opZ .unmount (opZ (.flush k) z).1).2 =
      (seenEvs (opZ (.flush k) z).1.ups ((Pkg00Front22.teardowns ((p.prog hy thr).sem (seeA (opZ (.flush k) z).1.w.S)).effs).filter (!inner26 ·))).2 := by
  rw [(client_unmount_z h k hd hn).1]
  have := fun w : W => Pkg00Front26.absorb_quiet .out 63 (opZ (.flush k) z).1.w.t none hq w
  exact congrArg (fun w : W => (seenEvs (opZ (.flush k) z).1.ups (w.evs.filter (!inner26 ·))).2) (this _)

/-! ## What a dispatch does -/

/-- The logs of the program among those of the machine: a label is that of the program times 8 (`encL`). -/
def own (ls : List (Nat × Val)) : List (Nat × Val) := ls.filterMap fun x => if x.1 % 8 = 0 && x.1 < guardL then some (x.1 / 8, x.2) else none

theorem own_evs (l : Nat) (v : Val) : ownLogs [.log none l v] = (own [(l, v)]).map logEv := by
  by_cases h : (decide (l % 8 = 0) && decide (l < guardL)) = true <;> simp only [ownLogs, own, List.filterMap_cons, List.filterMap_nil, h] <;> rfl

theorem ensure_keeps (w : W) : w.ensure.halt = w.halt ∧ w.ensure.evs = w.evs ∧ w.ensure.dead = w.dead ∧
    (w.ensure.tasks = w.tasks ∨ w.ensure.tasks = w.tasks ++ [.flush]) := by
  unfold W.ensure; split
  · exact ⟨rfl, rfl, rfl, .inl rfl⟩
  · dsimp only; split
    · exact ⟨rfl, rfl, rfl, .inl rfl⟩
    · exact ⟨rfl, rfl, rfl, .inr rfl⟩

/-- **A statement of a handler that calls no reset function**: it does to the variables what `Acts` says, the program sees its log, and it changes neither the
    document nor the boundaries; of the tasks only the flush of a batch can be new. -/
theorem act_stmt (a : CAct) {w : W} (hw : Wf w.S) (hr : resets w a = none) : ∃ ls, Acts w.S [a] ls (act a w).1.S ∧
    (act a w).2 = (own ls).map logEv ∧ (act a w).1.halt = w.halt ∧ bnds (act a w).1.t = bnds w.t ∧ (act a w).1.t.dom = w.t.dom ∧
      ((act a w).1.tasks = w.tasks ∨ (act a w).1.tasks = w.tasks ++ [.flush]) := by
  obtain ⟨k1, _, k3, k4⟩ := ensure_keeps { w with evs := [] }
  have hb : bnds (w.t.map (markM .out w.S (runFn none true [a] w.S).ws)) = bnds w.t :=
    congrArg (List.filterMap Pkg00Front26.toBnd) (callE_acts.specs_mark _ _ _ w.t)
  have hd : (w.t.map (markM .out w.S (runFn none true [a] w.S).ws)).dom = w.t.dom := dom_map (same_mark _ _ _) _
  have key : act a w = (let r := alone (fun w => (callE [a] w).1) w; (r.1, ownLogs r.2)) := by unfold act; rw [hr]
  have hS : (callE [a] { w with evs := [] }).1.S = (runFn none true [a] w.S).S := by simp only [callE, Pkg00Front26.cut_one]; split <;> rfl
  have hf : Acts w.S [a] (logged (runFn none true [a] w.S).evs) (act a w).1.S := by rw [key]; exact hS ▸ fn_acts none [a] w.S hw
  rw [key] at hf ⊢
  cases a with
  | log l e =>
    refine ⟨_, hf, ?_, ?_⟩
    · simp only [alone, callE, Pkg00Front26.cut_one, runFn, List.isEmpty_nil, ite_true, W.add, W.put]
      simp only [List.filter_cons, List.filter_nil, logged, List.filterMap_cons, List.filterMap_nil, List.nil_append]
      by_cases hl : l = guardL
      · subst hl; simp [own, ownLogs]
      · simp only [bne_iff_ne, ne_eq, hl, not_false_eq_true, ite_true]; exact own_evs _ _
    · simp only [alone, callE, Pkg00Front26.cut_one, runFn, List.isEmpty_nil, ite_true, W.add, W.put]
      exact ⟨trivial, trivial, trivial, .inl trivial⟩
  | set s e =>
    refine ⟨_, hf, ?_, ?_⟩
    · have he : (callE [.set s e] { w with evs := [] }).1.evs = [] := by
        have e0 : (runFn none true [.set s e] w.S).evs = [] := rfl
        simp only [callE, Pkg00Front26.cut_one, apply_ite W.evs, W.add, W.put, e0, List.filter_nil, (ensure_keeps _).2.1, List.append_nil, ite_self]
      show ownLogs (callE [.set s e] { w with evs := [] }).1.evs = _
      rw [he]; rfl
    · simp only [alone, callE, Pkg00Front26.cut_one] at hb hd ⊢
      split
      · exact ⟨rfl, rfl, rfl, .inl rfl⟩
      · exact ⟨k1, hb, hd, k4⟩
  | skip =>
    refine ⟨_, hf, ?_, ?_⟩
    · simp [alone, callE, Pkg00Front26.cut_one, runFn, ownLogs, own, logged, W.put, W.add]
    · simp only [alone, callE, Pkg00Front26.cut_one, runFn, List.isEmpty_nil, ite_true, W.add, W.put]
      exact ⟨trivial, trivial, trivial, .inl trivial⟩

/-- The machine after a statement whose exception, if there is one, is that of the handler. -/
def freed (w : W) : W := match w.halt with
  | some (.threw _) => { w with halt := none }
  | _ => w

/-- **What the statements of handlers do**, one after the other: `Did w as evs w'` says that `as` has the side effects `evs` and leaves the
    machine `w'`. A statement is the call of the reset function of a boundary of the tree (svelte-boundary.reset), or it is a log or an assignment, which does what
    `Acts` says and leaves the document as it is (`act_stmt`). An exception of a derived that has a boundary around its owner goes there, and the statements after it run (`held`,
    svelte-boundary.catch.update-outside-derived). `flushSync()` is the whole flush (`sync`, sec-flushsync). -/
inductive Did : W → List CAct → List Ev → W → Prop
  | nil {w : W} : Did w [] [] w
  | reset {w w' : W} {a : CAct} {b : Bnd} {as : List CAct} {evs : List Ev} : resets w a = some b →
      Did (freed (alone (resetH b) w).1) as evs w' → Did w (a :: as) ((alone (resetH b) w).2 ++ evs) w'
  | stmt {w w1 w' : W} {a : CAct} {as : List CAct} {ls : List (Nat × Val)} {evs : List Ev} : resets w a = none → Acts w.S [a] ls w1.S →
      w1.halt = w.halt → bnds w1.t = bnds w.t → w1.t.dom = w.t.dom → (w1.tasks = w.tasks ∨ w1.tasks = w.tasks ++ [.flush]) →
      Did w1 as evs w' → Did w (a :: as) ((own ls).map logEv ++ evs) w'
  | sync {w w' : W} {a : CAct} {as : List CAct} {evs : List Ev} : flushes a = true →
      Did (freed (alone syncH w).1) as evs w' → Did w (a :: as) ((alone syncH w).2 ++ evs) w'
  | held {w w1 w' : W} {e : CE} {v : Val} {b : Bnd} {as : List CAct} {ls : List (Nat × Val)} {evs : List Ev} : Acts w.S [.log guardL e] ls w1.S →
      w1.halt = w.halt → bnds w1.t = bnds w.t → w1.t.dom = w.t.dom → (w1.tasks = w.tasks ∨ w1.tasks = w.tasks ++ [.flush]) →
      thrown (Pkg00Front22.run e w.S).2.1.v = some v → heldBy w1 v = some b →
      Did (freed (hold b v w1).1) as evs w' → Did w (.log guardL e :: as) ((own ls).map logEv ++ (hold b v w1).2 ++ evs) w'

theorem did_append {w w1 w2 : W} {as bs : List CAct} {e1 e2 : List Ev} (h : Did w as e1 w1) (h' : Did w1 bs e2 w2) :
    Did w (as ++ bs) (e1 ++ e2) w2 := by
  induction h with
  | nil => exact h'
  | reset a _ ih => rw [List.append_assoc]; exact .reset a (ih h')
  | sync a _ ih => rw [List.append_assoc]; exact .sync a (ih h')
  | stmt a b c d e f _ ih => rw [List.append_assoc]; exact .stmt a b c d e f (ih h')
  | held a b c d e f g _ ih => rw [List.append_assoc]; exact .held a b c d e f g (ih h')

/-- No exception of a `reset()` is on its way. -/
def Calm (w : W) : Prop := ∀ v, w.halt ≠ some (.threw v)

theorem freed_calm (w : W) : Calm (freed w) := by
  intro v; unfold freed; split
  · simp
  · rename_i h; exact fun h' => h v h'

theorem calm_freed {w : W} (h : Calm w) : freed w = w := by
  unfold freed; split
  · rename_i v hv; exact absurd hv (h v)
  · rfl

theorem act_did (a : CAct) {w : W} (hw : WOk true t w) (hc : Calm w) {as : List CAct} {evs : List Ev} {w' : W} (h : Did (freed (act a w).1) as evs w') :
    Did w (a :: as) ((act a w).2 ++ evs) w' := by
  cases hr : resets w a with
  | some b =>
    have : act a w = alone (resetH b) w := by unfold act; rw [hr]
    rw [this] at h ⊢; exact .reset hr h
  | none =>
    obtain ⟨ls, g1, g2, g3, g4, g5, g6⟩ := act_stmt a hw.wf hr
    rw [calm_freed (fun v => by rw [g3]; exact hc v)] at h
    rw [g2]; exact .stmt hr g1 g3 g4 g5 g6 h

theorem log_calm (l : Nat) (e : CE) {w : W} (hw : WOk true t w) (hc : Calm w) : Calm (act (.log l e) w).1 := by
  obtain ⟨_, _, _, g3, _⟩ := act_stmt (.log l e) hw.wf rfl
  exact fun v => by rw [g3]; exact hc v

theorem freed_ok {w : W} (h : WOk true t w) : WOk true t (freed w) := by unfold freed; split <;> exact h

theorem caught_eq (o : OutZ) (ho : o.err = none) : o.caught.done = o.done ∧ o.caught.evs = o.evs ∧ o.caught.w = freed o.w := by
  unfold OutZ.caught freed; rw [ho]; split
  · rename_i hh _; rw [hh]; exact ⟨rfl, rfl, rfl⟩
  · rename_i hh; split
    · rename_i v hv; exact absurd rfl (hh v hv)
    · exact ⟨rfl, rfl, rfl⟩

/-- **A function does what its statements say**, up to the first exception, and no exception leaves it for the runtime. -/
theorem execZ_did (F : Bool → Nat → Val) (pas : Bool) : ∀ (as : List CAct) (k : Nat) (q : Evt) (w : W), WOk true t w → Calm w →
    Did w (execZ F pas k as q w).done (execZ F pas k as q w).evs (execZ F pas k as q w).w ∧ Calm (execZ F pas k as q w).w
  | [], k, q, w, _, hc => by cases k <;> exact ⟨.nil, hc⟩
  | a :: as, k + 1, q, w, h, hc => by cases a <;> (simp only [execZ]; exact execZ_did F pas as _ q w h hc)
  | .skip :: as, 0, q, w, h, hc => by rw [execZ]; exact execZ_did F pas as 0 q w h hc
  | .set s e :: as, 0, q, w, h, hc => by
    rw [execZ]
    split
    · rename_i x hx
      obtain ⟨c1, c2, c3⟩ := caught_eq ⟨(act (.set s (sub (F q.prevented) e)) w).1, q, [.set s (sub (F q.prevented) e)], (act (.set s (sub (F q.prevented) e)) w).2, none⟩ rfl
      rw [c1, c2, c3]
      refine ⟨?_, freed_calm _⟩
      have := act_did (.set s (sub (F q.prevented) e)) h hc .nil
      rwa [List.append_nil] at this
    · rename_i hx
      have h1 : Calm (act (.set s (sub (F q.prevented) e)) w).1 := fun v => by rw [hx]; simp
      obtain ⟨g1, g2⟩ := execZ_did F pas as 0 q _ (act_ok _ h) h1
      exact ⟨act_did _ h hc (by rw [calm_freed h1]; exact g1), g2⟩
  | .log l e :: as, 0, q, w, h, hc => by
    have h1 := log_calm l (sub (F q.prevented) e) h hc
    have h2 := act_ok (.log l (sub (F q.prevented) e)) h
    have h0 : ∀ {as evs w'}, Did (act (.log l (sub (F q.prevented) e)) w).1 as evs w' →
        Did w (.log l (sub (F q.prevented) e) :: as) ((act (.log l (sub (F q.prevented) e)) w).2 ++ evs) w' :=
      fun g => act_did _ h hc (by rw [calm_freed h1]; exact g)
    have hs := h0 .nil
    rw [List.append_nil] at hs
    have hn := fun k q => execZ_did F pas as k q _ h2 h1
    rw [execZ]
    split
    · rename_i hl
      have hs' : ∀ {as evs w'}, Did (freed (alone syncH w).1) as evs w' → Did w (.log l (sub (F q.prevented) e) :: as) ((alone syncH w).2 ++ evs) w' :=
        fun g => .sync (by simp [flushes, hl]) g
      dsimp only
      split
      · obtain ⟨c1, c2, c3⟩ := caught_eq ⟨(alone syncH w).1, q, [.log l (sub (F q.prevented) e)], (alone syncH w).2, none⟩ rfl
        rw [c1, c2, c3]
        have := hs' .nil
        rw [List.append_nil] at this
        exact ⟨this, freed_calm _⟩
      · rename_i hx
        have hf : Calm (alone syncH w).1 := fun v => by rw [hx]; simp
        obtain ⟨n1, n2⟩ := execZ_did F pas as 0 q _ (kept_ok.sync w h) hf
        exact ⟨hs' (by rw [calm_freed hf]; exact n1), n2⟩
    split
    · rename_i hl
      dsimp only
      split
      · rename_i v hv
        split
        · rename_i b hb
          subst hl
          obtain ⟨ls, g1, g2, g3, g4, g5, g6⟩ := act_stmt (.log guardL (sub (F q.prevented) e)) h.wf rfl
          have h3 := kept_ok.hold b v _ h2
          have hd : ∀ {as evs w'}, Did (freed (hold b v (act (.log guardL (sub (F q.prevented) e)) w).1).1) as evs w' →
              Did w (.log guardL (sub (F q.prevented) e) :: as) ((act (.log guardL (sub (F q.prevented) e)) w).2 ++ (hold b v (act (.log guardL (sub (F q.prevented) e)) w).1).2 ++ evs) w' :=
            fun g => by rw [g2]; exact .held g1 g3 g4 g5 g6 hv hb g
          split
          · obtain ⟨c1, c2, c3⟩ := caught_eq ⟨(hold b v (act (.log guardL (sub (F q.prevented) e)) w).1).1, q, [.log guardL (sub (F q.prevented) e)],
              (act (.log guardL (sub (F q.prevented) e)) w).2 ++ (hold b v (act (.log guardL (sub (F q.prevented) e)) w).1).2, none⟩ rfl
            rw [c1, c2, c3]
            have := hd .nil
            rw [List.append_nil] at this
            exact ⟨this, freed_calm _⟩
          · rename_i hx
            have hf : Calm (hold b v (act (.log guardL (sub (F q.prevented) e)) w).1).1 := fun v => by rw [hx]; simp
            obtain ⟨n1, n2⟩ := execZ_did F pas as 0 q _ h3 hf
            exact ⟨hd (by rw [calm_freed hf]; exact n1), n2⟩
        · split
          · exact ⟨h0 (hn _ _).1, (hn _ _).2⟩
          · exact ⟨hs, h1⟩
      · exact ⟨h0 (hn _ _).1, (hn _ _).2⟩
    · split <;> first | exact ⟨hs, h1⟩ | exact ⟨h0 (hn _ _).1, (hn _ _).2⟩

/-- The side effects of the calls, without the errors. -/
def AccZ.evs (a : AccZ) : List Ev := a.parts.flatMap (·.evs)

theorem runHsZ_did (F : Fields) (pas : Bool) (st : Station) (w0 : W) : ∀ (fs : List (List CAct)) (a : AccZ), WOk true t a.w → Calm a.w →
    Did w0 a.done a.evs a.w → Did w0 (runHsZ F pas st fs a).done (runHsZ F pas st fs a).evs (runHsZ F pas st fs a).w ∧
      Calm (runHsZ F pas st fs a).w ∧ WOk true t (runHsZ F pas st fs a).w
  | [], a, h, hc, hd => ⟨hd, hc, h⟩
  | f :: fs, a, h, hc, hd => by
    simp only [runHsZ]; split
    · exact ⟨hd, hc, h⟩
    · obtain ⟨g1, g2⟩ := execZ_did (F st) pas f 0 a.q a.w h hc
      refine runHsZ_did F pas st w0 fs _ (execZ_kept kept_ok _ _ f 0 _ _ h) g2 ?_
      simp only [AccZ.done, AccZ.evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact did_append hd g1

theorem runGsZ_did (F : Fields) (pas : Bool) (ty : String) (st : Station) (w0 : W) : ∀ (fs : List (Key × List CAct)) (a : AccZ), WOk true t a.w → Calm a.w →
    Did w0 a.done a.evs a.w → Did w0 (runGsZ F pas ty st fs a).done (runGsZ F pas ty st fs a).evs (runGsZ F pas ty st fs a).w ∧
      Calm (runGsZ F pas ty st fs a).w ∧ WOk true t (runGsZ F pas ty st fs a).w
  | [], a, h, hc, hd => ⟨hd, hc, h⟩
  | f :: fs, a, h, hc, hd => by
    simp only [runGsZ]; split
    · exact ⟨hd, hc, h⟩
    · split
      · exact runGsZ_did F pas ty st w0 fs _ h hc hd
      · obtain ⟨g1, g2⟩ := execZ_did (F st) pas f.2 0 a.q a.w h hc
        refine runGsZ_did F pas ty st w0 fs _ (execZ_kept kept_ok _ _ f.2 0 _ _ h) g2 ?_
        simp only [AccZ.done, AccZ.evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact did_append hd g1

theorem runStsZ_did (F : Fields) (pas : Bool) (ty : String) (w0 : W) : ∀ (sts : List Station) (a : AccZ), WOk true t a.w → Calm a.w →
    Did w0 a.done a.evs a.w → Did w0 (runStsZ F pas ty sts a).done (runStsZ F pas ty sts a).evs (runStsZ F pas ty sts a).w ∧ Calm (runStsZ F pas ty sts a).w
  | [], a, _, hc, hd => ⟨hd, hc⟩
  | st :: sts, a, h, hc, hd => by
    simp only [runStsZ]; split
    · exact ⟨hd, hc⟩
    · split
      · obtain ⟨g1, g2, g3⟩ := runGsZ_did F pas ty st w0 (liveFns ty st a.w) a h hc hd
        exact runStsZ_did F pas ty w0 sts _ g3 g2 g1
      · obtain ⟨g1, g2, g3⟩ := runHsZ_did F pas st w0 st.fns a h hc hd
        exact runStsZ_did F pas ty w0 sts _ g3 g2 g1

/-! ## Exceptions of handlers -/

theorem split3 (ps : List CalledZ) : ps = ps.takeWhile (!·.deleg) ++ ((ps.dropWhile (!·.deleg)).takeWhile (·.deleg) ++
    (ps.dropWhile (!·.deleg)).dropWhile (·.deleg)) := by
  rw [List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]

/-- **Every error of a handler is reported** (event.delegate.errors): each one is among what the window and the process see, during the
    dispatch or in a microtask after it. -/
theorem seenZ_errs {ps : List CalledZ} {c : CalledZ} {v : Val} (hc : c ∈ ps) (hv : c.err = some v) : errZ "error" v ∈ seenZ ps ∨ errZ "late" v ∈ seenZ ps := by
  have direct : ∀ qs : List CalledZ, c ∈ qs → errZ "error" v ∈ qs.flatMap fun p => p.evs ++ (p.err.map (errZ "error")).toList := fun qs h =>
    List.mem_flatMap.mpr ⟨c, h, by simp [hv]⟩
  rw [split3 ps] at hc
  simp only [seenZ, List.mem_append]
  rcases List.mem_append.mp hc with h | h
  · exact .inl (.inl (.inl (.inl (.inl (direct _ h)))))
  · rcases List.mem_append.mp h with h | h
    · have hm : v ∈ ((ps.dropWhile (!·.deleg)).takeWhile (·.deleg)).filterMap (·.err) := List.mem_filterMap.mpr ⟨c, h, hv⟩
      rw [← List.take_append_drop 1 (((ps.dropWhile (!·.deleg)).takeWhile (·.deleg)).filterMap (·.err))] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨v, hm, rfl⟩))))
      · exact .inr (.inr (List.mem_map.mpr ⟨v, hm, rfl⟩))
    · exact .inl (.inl (.inr (direct _ h)))

/-- **An event on any component** (conformance.runtime.client, sec-event-attributes-client): in every state that a component reaches, the statements that
    the called functions ran do to the machine what `Did` says, and nothing else happens before the next flush. An exception of a handler, also one of a
    derived that it reads or of the content that its `reset()` creates, goes to no boundary and does not end the operation; each
    is reported. A reset function that a handler has called does nothing more in this event (`used`, svelte-boundary.reset-noop). -/
theorem client_event_z {hy thr : Bool} {p : AppZ} {z : StZ} (h : ReachedZ hy thr p z) (hd : z.w.dead = false) (hn : z.w.halt = none) (e : Event) :
    let a := fireZ z e
    opZ (.event e) z = z.next a.how a.w (seenZ a.parts) ∧ Did { z.w with used := [] } a.done a.evs (opZ (.event e) z).1.w ∧
      (∀ v, (opZ (.event e) z).1.w.halt ≠ some (.threw v)) ∧
      ∀ c ∈ a.parts, ∀ v, c.err = some v → errZ "error" v ∈ seenZ a.parts ∨ errZ "late" v ∈ seenZ a.parts := by
  intro a
  have he : opZ (.event e) z = z.next a.how a.w (seenZ a.parts) := by
    unfold opZ; simp only [hn, hd, Option.isSome_none, Bool.false_eq_true, ite_false]; rfl
  obtain ⟨g1, g2⟩ := runStsZ_did (fieldsOf z.y e) (passiveTypes.contains e.type) e.type { z.w with used := [] } (stations e z.y.rows) ⟨{ z.w with used := [] }, {}, []⟩ (reachedZ_ok h).1
    (fun v => by simp [hn]) .nil
  rw [he]
  exact ⟨rfl, g1, g2, fun c hc v hv => seenZ_errs hc hv⟩

end SvelteSSR.Pkg00Front27
