/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the tasks of the microtask queue: the call of a
  deferred configuration, the beginning of a delay, and ApplyAnimation.
-/
import SvelteRender.Pkg21StdlibMotion06Drain

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03 (Js World)
open Pkg21StdlibMotion05 (keyOf normKey at_put callDeferred flip Obj Factory runProg)

variable {C : Ctx}

/-- What a deferred configuration does to the maps: the entry of the counterpart is removed, and, if there is
    none, its own. (sec-makecrossfadetransition, step 1.c) -/
theorem callDeferred_maps (J : Js) (W : World) (H : Nat → Obj) (F : Factory) (w : Bool) (n p : Nat) (st : Pkg21StdlibMotion05.St) :
    (callDeferred J W H F (clos w n p) st).1 = st.put (if (st.at (!w) (keyOf H p)).isSome then !w else w) (keyOf H p) none := by
  unfold callDeferred clos
  simp only [runProg, Pkg21StdlibMotion05.Trans.side, keyOf]
  rcases Option.eq_none_or_eq_some (st.at (!w) ((H p).get "key")) with h | ⟨o, h⟩
  · simp only [h, Option.isSome_none, Bool.false_eq_true, ite_false]
    split
    · split <;> rfl
    · rfl
  · simp only [h, Option.isSome_some, ite_true, List.lookup, BEq.rfl]
    split
    · next heq =>
      obtain ⟨c, hc, _⟩ := Pkg21StdlibMotion05.crossfade_css J W o n F.defaults (H p).forIn
      rw [hc] at heq; cases heq
    · rfl

theorem list_other {S S' : St} {r : Nat} {f : Run → Run} (runs : S'.runs = (S.onRun r f).runs) {r' : Nat} (h : r' ≠ r) : S'.runs[r']? = S.runs[r']? := by
  rw [runs, onRun_get, ite_eq_right h]

/-- The call of a deferred configuration in the microtask queue. (sec-runtransition, step 2.b) -/
theorem doTask_deferred {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S : St} {r : Nat} (h : Mid C M I0 D (.deferred r :: rem) none S) :
    let S' := doTask C S (.deferred r)
    ∃ x i w p, S.runs[r]? = some x ∧ x.got = .later i (clos w x.node p) ∧ Mid C M I0 D rem none S' ∧ Calm S S' ∧
      (S'.maps = fun i' => if i' = i then (S.maps i).put (if ((S.maps i).at (!w) (keyOf C.H p)).isSome then !w else w) (keyOf C.H p) none else S.maps i') ∧
      ∃ y, S'.runs[r]? = some y ∧ y.cf = cfOf (callDeferred C.J (C.world S) C.H (C.pairs i) (clos w x.node p) (S.maps i)).2.2 := by
  intro S'
  obtain ⟨_, x, hx, hM, ha, hp, hc, ⟨i, c, hg⟩, hq⟩ := h.pend r List.mem_cons_self
  have ok := h.core.runs r x hx
  obtain ⟨_, b, k, j, hs⟩ := pend_alive h (List.mem_cons_self) hx
  obtain ⟨w, p, rfl⟩ : ∃ w p, c = clos w x.node p := by
    have := ok.src
    unfold SrcOk GotOk at this
    rw [hs] at this
    obtain ⟨d, _, _, this⟩ := this
    split at this
    · obtain ⟨_, _, _, _, this⟩ := this; rw [hg] at this; cases this
    · rw [hg] at this; injection this with _ e; exact ⟨_, _, e⟩
  refine ⟨x, i, w, p, hx, hg, ?_⟩
  have nd : Task.deferred r ∉ rem ++ S.tasks := fun m => by
    have := h.nodup
    rw [List.cons_append, List.filterMap_cons_some (f := Task.run?) (b := r) rfl, List.nodup_cons] at this
    exact this.1 (List.mem_filterMap.2 ⟨_, m, rfl⟩)
  have hm := callDeferred_maps C.J (C.world S) C.H (C.pairs i) w x.node p (S.maps i)
  have hS' : S' = (let y := callDeferred C.J (C.world S) C.H (C.pairs i) (clos w x.node p) (S.maps i)
        let S := { S with maps := fun i' => if i' = i then y.1 else S.maps i' }
        match cfOf y.2.2 with
        | some cf => launch C (S.onRun r fun x => { x with cf := some cf }) r cf x.cp
        | none => S.onRun r (Run.abort .threw)) := by
    show doTask C S (.deferred r) = _
    unfold doTask
    simp only [hx, ha, hg, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  dsimp only at hS'
  rw [hm] at hS'
  generalize (fun i' => if i' = i then (S.maps i).put (if ((S.maps i).at (!w) (keyOf C.H p)).isSome then !w else w) (keyOf C.H p) none else S.maps i') = mp at *
  obtain ⟨c1, l1⟩ := h.core.maps mp
  generalize hS1 : ({ S with maps := mp } : St) = S1 at *
  have e1 : S1.runs = S.runs ∧ S1.blocks = S.blocks ∧ S1.now = S.now ∧ S1.tasks = S.tasks ∧ S1.groups = S.groups ∧ S1.next = S.next ∧ S1.maps = mp := by
    rw [← hS1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e1
  have hx1 : S1.runs[r]? = some x := by rw [e1]; exact hx
  have runs : ∀ f, (S1.onRun r f).runs = (S.onRun r f).runs := fun f => by show S1.runs.modify r f = _; rw [e1]; rfl
  have sk1 : ∀ f, SameSkel S (S1.onRun r f) := fun f => ⟨e6, fun b => by show (S1.blocks b).shown.map _ = _; rw [e2]; rfl,
    fun b => by show (S1.blocks b).leaving.map _ = _; rw [e2]; rfl, fun b => by show (S1.blocks b).dom = _; rw [e2]⟩
  cases hr : cfOf (callDeferred C.J (C.world S) C.H (C.pairs i) (clos w x.node p) (S.maps i)).2.2 with
  | none =>
    rw [hr] at hS'
    dsimp only at hS'
    obtain ⟨c2, l2⟩ := c1.onRun C r (Run.abort .threw) fun y hy ok => abort_ok C ok .threw fun _ => by
      obtain rfl : y = x := Option.some.inj (hy.symm.trans hx1)
      exact ⟨i, _, S, S.maps i, hg, hr⟩
    rw [← hS'] at c2 l2
    have g : S'.runs[r]? = some (x.abort .threw) := by rw [hS', onRun_get, ite_eq_left rfl, hx1]; rfl
    refine ⟨h.taskRun r (Run.abort .threw) c2 (l1.trans l2) (by rw [hS']; exact e3) (by rw [hS']; exact e4) (by rw [hS']; exact e2) (by rw [hS']; exact runs _) (.inl rfl) nd (.inl rfl)
      fun y hy => ?_, ⟨l1.trans l2, by rw [hS']; exact sk1 _, by rw [hS']; exact e3, by rw [hS']; exact e5, [], by rw [hS', List.append_nil]; exact e4, fun _ h => by cases h⟩,
      by rw [hS']; exact e7, _, g, (abort_soft .threw x).cf.trans hc⟩
    obtain rfl : y = x := Option.some.inj (hy.symm.trans hx)
    unfold Run.abort
    rw [ha]
    exact ⟨fun e => (by cases e), fun tm e => by rw [show _ = Phase.task from hp] at e; cases e⟩
  | some cf =>
    rw [hr] at hS'
    dsimp only at hS'
    obtain ⟨c2, l2⟩ := c1.onRun C r (fun x => { x with cf := some cf }) fun y hy ok1 => by
      obtain rfl : y = x := Option.some.inj (hy.symm.trans hx1)
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => (by rw [hc] at e; cases e), fun _ e => e⟩, ok1.node, ok1.req, ok1.src, ?_, ok1.cp, ?_, ok1.why⟩
      · unfold CfOk
        dsimp only
        rw [hg]
        exact fun cf' e => ⟨S, S.maps i, by rw [hr]; exact e⟩
      · have := ok1.phase
        unfold PhaseOk at this ⊢
        dsimp only
        rw [hp] at this ⊢; exact this
    have m : Mid C M I0 D rem (some r) (S1.onRun r fun x => { x with cf := some cf }) :=
      h.taskRun r (fun x => { x with cf := some cf }) c2 (l1.trans l2) e3 e4 e2 (runs _) (.inl rfl) nd (.inr rfl) fun y hy => ⟨fun _ _ => rfl, fun tm e => ⟨e, rfl⟩⟩
    have g : (S1.onRun r fun x => { x with cf := some cf }).runs[r]? = some { x with cf := some cf } := by rw [onRun_get, ite_eq_left rfl, hx1]; rfl
    obtain ⟨m', l', sk', mp', n', _, g', _, ex, ht, hex⟩ := m.launch g hM ha rfl (hq.trans e3.symm)
    replace hS' : S' = launch C (S1.onRun r fun x => { x with cf := some cf }) r cf ({ x with cf := some cf } : Run).cp := hS'
    rw [← hS'] at m' l' sk' mp' n' g' ht
    obtain ⟨y, hy, ky⟩ := l'.runs r _ g
    exact ⟨m', ⟨(l1.trans l2).trans l', (sk1 _).trans sk', n'.trans e3, g'.trans e5, ex, ht.trans (by rw [show (S1.onRun r _).tasks = S1.tasks from rfl, e4]), fun t ht => ⟨r, hex t ht⟩⟩,
      mp'.trans e7, y, hy, ky.cf cf rfl⟩

/-- The beginning of a delay. (sec-runtransition, step 6.a) -/
theorem doTask_begin {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S : St} {r : Nat} (h : Mid C M I0 D (.begin r :: rem) none S) :
    let S' := doTask C S (.begin r)
    Mid C M I0 D rem none S' ∧ Calm S S' ∧ S'.maps = S.maps ∧ S'.tasks = S.tasks := by
  intro S'
  obtain ⟨x, cf, hx, hc, hi⟩ := h.begin_ r List.mem_cons_self
  cases ha : x.aborted with
  | some w =>
    have hS' : S' = S := by
      show doTask C S (.begin r) = _
      unfold doTask
      simp only [hx, ha, Option.isSome_some, ite_true]
    rw [hS']
    refine ⟨h.skip fun r' y e hy => ?_, .refl S, rfl, rfl⟩
    rcases e with e | e
    · cases e
    · injection e with e; subst e
      obtain rfl : y = x := Option.some.inj (hy.symm.trans hx)
      rw [ha]; exact fun e => by cases e
  | none =>
    have nd : Task.deferred r ∉ rem ++ S.tasks := fun m => by
      obtain ⟨_, y, hy, _, _, _, hc', _⟩ := h.pend r (List.mem_cons_of_mem _ m)
      obtain rfl : y = x := Option.some.inj (hy.symm.trans hx)
      rw [hc] at hc'; cases hc'
    generalize hfs : (if x.intro && x.cp.isNone then firstFrame C (C.world S) cf else []) = fs
    have hS' : S' = S.onRun r fun x => { x with phase := .delay (x.req + (cf.num C "delay").val), frames := fs } := by
      show doTask C S (.begin r) = _
      unfold doTask
      simp only [hx, ha, hc, Option.isSome_none, Bool.false_eq_true, ite_false, hfs]
    obtain ⟨c1, l1⟩ := h.core.onRun C r (fun x => { x with phase := .delay (x.req + (cf.num C "delay").val), frames := fs }) fun y hy ok => by
      obtain rfl : y = x := Option.some.inj (hy.symm.trans hx)
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun _ e => e⟩, ok.node, ok.req, ok.src, ok.cf, ok.cp, ⟨cf, C.world S, hc, hi, rfl, hfs.symm⟩, ?_⟩
      unfold WhyOk; dsimp only; rw [ha]; trivial
    rw [hS']
    refine ⟨h.taskRun r _ c1 l1 rfl rfl rfl rfl (.inr rfl) nd (.inl rfl) fun y hy => ⟨fun _ e => (by cases e), fun tm e => by cases e⟩,
      ⟨l1, ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl, rfl, [], by rw [List.append_nil]; rfl, fun _ h => by cases h⟩, rfl, rfl⟩

/-- The run of an animation of an item, with the rectangles before and after an update. (sec-applyanimation) -/
def FlipRun (C : Ctx) (S0 S' : St) (M b k node : Nat) (from_ : String → Dbl) (par : Nat → Nat) : Prop :=
  sameRect from_ ((C.world S0).rect node) = false → ∀ c, flip C.J (flipPage (C.page S0) node from_) node 1 0 (C.arg (par k)) = some c →
    ∃ (r : Nat) (x : Run), M ≤ r ∧ S'.runs[r]? = some x ∧ x.src = .anim b k from_ ∧ x.node = node ∧ x.got = .now (.lib c) ∧ x.req = S0.now

theorem FlipRun.mono {S0 S S' : St} {M b k node : Nat} {from_ : String → Dbl} {par : Nat → Nat} (l : Le S S') (h : FlipRun C S0 S M b k node from_ par) :
    FlipRun C S0 S' M b k node from_ par := fun h1 c h2 => by
  obtain ⟨r, x, e0, e1, e2, e3, e4, e5⟩ := h h1 c h2
  obtain ⟨y, hy, k⟩ := l.runs r x e1
  exact ⟨r, y, e0, hy, k.src.trans e2, k.node.trans e3, k.got.trans e4, k.req.trans e5⟩

/-- ApplyAnimation for an item that stays in its block. (sec-applyanimation) -/
theorem applyAnimation_mid {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S : St} (h : Mid C M I0 D rem none S) {b : Nat} {par : Nat → Nat}
    (hb : (C.blocks b).anim = some par) (m : Nat × Nat × (String → Dbl)) (hm : (m.1, m.2.1) ∈ S.shownIds b) :
    let S' := applyAnimation C b par S m
    Mid C M I0 D rem none S' ∧ Calm S S' ∧ S'.maps = S.maps ∧ ∃ S0, S0 = measured b S m ∧ S0.now = S.now ∧ S0.doc = S.doc ∧ FlipRun C S0 S' M b m.1 m.2.1 m.2.2 par := by
  intro S'
  obtain ⟨it, hit, e⟩ := List.mem_map.1 hm
  have hk : it.key = m.1 := congrArg Prod.fst e
  have hn : it.node = m.2.1 := congrArg Prod.snd e
  have hf : (S.blocks b).find m.1 = some it := by rw [← hk]; exact h.core.bi.find hit
  have iok := h.core.items b it (mem_items.2 (.inl hit))
  obtain ⟨c1, l1⟩ := h.core.abortOpt C .moved it.anim fun r x ho hx _ => by
    obtain ⟨y, hy, f, hs⟩ := iok.anim r ho
    obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
    exact ⟨_, _, _, hs⟩
  have e1 : (abortOpt S .moved it.anim).blocks = S.blocks ∧ (abortOpt S .moved it.anim).now = S.now ∧ (abortOpt S .moved it.anim).next = S.next ∧
      (abortOpt S .moved it.anim).maps = S.maps ∧ (abortOpt S .moved it.anim).tasks = S.tasks ∧ (abortOpt S .moved it.anim).groups = S.groups ∧
      (abortOpt S .moved it.anim).runs.length = S.runs.length := by
    cases it.anim <;> simp [Pkg21StdlibMotion06.abortOpt, St.onRun]
  have old1 : ∀ (r : Nat) (y : Run), (abortOpt S .moved it.anim).runs[r]? = some y → ∃ z, S.runs[r]? = some z ∧ (y = z ∨ ((r < M ∨ ∃ cf, z.got = .now cf) ∧ Soft z y)) := fun r y hy => by
    obtain ⟨z, hz, e⟩ := abortOpt_old hy
    refine ⟨z, hz, e.imp id fun e => ⟨.inr ?_, e.2⟩⟩
    obtain ⟨y', hy', f, hs⟩ := iok.anim r e.1
    obtain rfl : z = y' := Option.some.inj (hz.symm.trans hy')
    have := (h.core.runs r z hz).src
    unfold SrcOk at this
    rw [hs] at this
    obtain ⟨_, _, _, _, _, c, _, _, _, _, e⟩ := this
    exact ⟨_, e⟩
  have hS' : S' = (let S := abortOpt S .moved it.anim
      if sameRect m.2.2 ((C.world S).rect m.2.1) then S
      else
        let r := S.runs.length
        match flip C.J (flipPage (C.page S) m.2.1 m.2.2) m.2.1 1 0 (C.arg (par m.1)) with
        | none => S
        | some c => runTransition C (S.onItem b m.1 m.2.1 fun i => { i with anim := some r }) m.2.1 (.anim b m.1 m.2.2) true (.now (.lib c)) true none) := by
    show applyAnimation C b par S m = _
    unfold applyAnimation
    rw [hf]
    rfl
  dsimp only at hS'
  have hme : abortOpt S .moved it.anim = measured b S m := by unfold measured; rw [hf]
  generalize abortOpt S .moved it.anim = S1 at *
  obtain ⟨b1, n1, x1, m1, t1, g1, len1⟩ := e1
  have sk1 : SameSkel S S1 := ⟨x1, fun b => by simp only [St.shownIds, b1], fun b => by simp only [St.outIds, b1], fun b => by rw [b1]⟩
  have calm1 : Calm S S1 := ⟨l1, sk1, n1, g1, [], by rw [t1, List.append_nil], fun _ h => by cases h⟩
  have mid1 : Mid C M I0 D rem none S1 := h.step c1 l1 n1 none [] (by rw [t1, List.append_nil]) (by rw [len1]; rfl) (fun r y hr hy => old1 r y hy)
    (List.getElem?_eq_none (by omega)) (fun _ => ⟨rfl, rfl⟩) (fun _ e => by cases e) (fun _ h => h) (fun _ _ _ _ e => by cases e) (fun q hq hD => absurd hq hD) sk1.shown
    (fun b i hi => ⟨i, by rw [← b1]; exact hi, rfl, rfl, fun _ => .inl rfl⟩) (fun b i hi => ⟨i, by rw [b1]; exact hi, rfl, rfl⟩)
  have doc1 : S1.doc = S.doc := by unfold St.doc; rw [b1]
  by_cases hr : sameRect m.2.2 ((C.world S1).rect m.2.1) = true
  · rw [ite_eq_left hr] at hS'
    rw [hS']
    exact ⟨mid1, calm1, m1, S1, hme, n1, doc1, fun h => by rw [hr] at h; cases h⟩
  · rw [ite_eq_right hr] at hS'
    cases hfl : flip C.J (flipPage (C.page S1) m.2.1 m.2.2) m.2.1 1 0 (C.arg (par m.1)) with
    | none =>
      rw [hfl] at hS'
      rw [hS']
      exact ⟨mid1, calm1, m1, S1, hme, n1, doc1, fun _ c h => by rw [hfl] at h; cases h⟩
    | some c =>
      rw [hfl] at hS'
      dsimp only at hS'
      rw [runTransition_eq] at hS'
      dsimp only at hS'
      have hdom : m.2.1 ∈ (S1.blocks b).dom := by rw [← hn, b1]; exact h.core.bi.dom b it.id (mem_ids.2 ⟨it, mem_items.2 (.inl hit), rfl⟩)
      generalize hx0 : newRun (S1.onItem b m.1 m.2.1 fun i => { i with anim := some S1.runs.length }) m.2.1 (.anim b m.1 m.2.2) true (.now (.lib c)) true none = x0 at hS'
      have fx : x0.src = .anim b m.1 m.2.2 ∧ x0.node = m.2.1 ∧ x0.got = .now (.lib c) ∧ x0.req = S1.now ∧ x0.cf = some (.lib c) ∧ x0.cp = none ∧ x0.aborted = none ∧ x0.phase = .task := by
        rw [← hx0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fx
      have x0ok : RunOk C S1 S1.runs.length x0 := by
        rw [← hx0]
        refine ⟨?_, Rat.le_refl, ⟨rfl, rfl, rfl, par, S1, c, hb, ⟨Rat.le_refl, b, hdom⟩, Bool.eq_false_iff.2 hr, hfl, rfl⟩, rfl, fun _ e => (by cases e), rfl, trivial⟩
        show m.2.1 < S1.next
        rw [← hn, x1]; exact h.core.bi.fresh b it.id (mem_ids.2 ⟨it, mem_items.2 (.inl hit), rfl⟩)
      obtain ⟨c2, l2⟩ := c1.append x0 x0ok
      obtain ⟨c3, l3⟩ := c2.onItem C b m.1 m.2.1 (fun i => { i with anim := some S1.runs.length }) (fun _ => rfl)
        (fun i _ hk _ ok => ⟨fun r e => by
          injection e with e; subst e
          exact ⟨x0, by show (S1.runs ++ [x0])[S1.runs.length]? = _; simp, m.2.2, by rw [f1, hk]⟩, ok.introRun, ok.outroRun, ok.got, ok.kept⟩)
        (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      generalize hS2 : appended (S1.onItem b m.1 m.2.1 fun i => { i with anim := some S1.runs.length }) x0 = S2 at hS'
      have e2 : S2 = { S1 with runs := S1.runs ++ [x0] }.onItem b m.1 m.2.1 fun i => { i with anim := some S1.runs.length } := by
        rw [← hS2]; unfold appended; rw [f3]; rfl
      rw [← e2] at c3 l3
      have sk2 : SameSkel S1 S2 := by
        have := onItem_skel { S1 with runs := S1.runs ++ [x0] } b m.1 m.2.1 (fun i => { i with anim := some S1.runs.length }) fun _ => rfl
        rw [← e2] at this
        exact ⟨this.next, this.shown, this.out, this.dom⟩
      have r2 : S2.runs = S1.runs ++ [x0] := by rw [e2]; rfl
      have get2 : S2.runs[S1.runs.length]? = some x0 := by rw [r2]; simp
      have mid2 : Mid C M I0 D rem (some S1.runs.length) S2 := by
        refine mid1.step c3 (l2.trans l3) (by rw [e2]; rfl) (some x0) [] (by rw [e2, List.append_nil]; rfl) (by rw [r2]; simp) (fun r y hr hy => ?_) get2 (fun e => by cases e)
          (fun x e => ?_) (fun _ h => h) (fun x b' k j e hs => ?_) (fun q hq hD => absurd hq hD) sk2.shown (fun b' i' hi' => ?_) (fun b' i hi => ?_)
        · rw [r2, List.getElem?_append_left hr] at hy; exact ⟨y, hy, .inl rfl⟩
        · obtain rfl := Option.some.inj e
          exact ⟨f8, f7, f4, fun c hc => (by rw [f6] at hc; cases hc), .inl ⟨by rw [f5]; exact fun e => (by cases e), rfl, rfl⟩⟩
        · obtain rfl := Option.some.inj e
          rw [f1] at hs; cases hs
        · rw [e2, Blk.items, onItem_shown, onItem_leaving, ← List.map_append] at hi'
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
          refine ⟨i, hi, ?_⟩
          split <;> exact ⟨rfl, rfl, fun _ => .inl rfl⟩
        · rw [e2, onItem_leaving]
          refine ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩
          split <;> exact ⟨rfl, rfl⟩
      obtain ⟨m', l', sk', mp', n', _, g', _, ex, ht, hex⟩ := mid2.launch get2 mid1.len f7 f5 (f4.trans (by rw [e2]; rfl))
      rw [f6] at m' l' sk' mp' n' g' ht
      have hS' : S' = launch C S2 S1.runs.length (.lib c) none := hS'
      rw [← hS'] at m' l' sk' mp' n' g' ht
      have calm2 : Calm S1 S' := ⟨(l2.trans l3).trans l', sk2.trans sk', n'.trans (by rw [e2]; rfl), g'.trans (by rw [e2]; rfl), ex, ht.trans (by rw [e2]; rfl), fun t ht => ⟨_, hex t ht⟩⟩
      refine ⟨m', calm1.trans calm2, mp'.trans (by rw [e2]; exact m1), S1, hme, n1, doc1, fun _ c' h => ?_⟩
      rw [hfl] at h
      obtain rfl := Option.some.inj h
      obtain ⟨y, hy, ky⟩ := l'.runs _ x0 get2
      exact ⟨S1.runs.length, y, mid1.len, hy, ky.src.trans f1, ky.node.trans f2, ky.got.trans f3, ky.req.trans f4⟩

end Pkg21StdlibMotion06
end SvelteRender
