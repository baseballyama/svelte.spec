/-
  Annex D.6 (SvelteRender), work package 15-components-10: the requirements on `unmount` with `outro: true` and on the intro option of `mount`.

  The mounted root is the only unit of a slot of its own (`rootT`), so `unmount` removes it as the switch of a dynamic component
  element removes the old instance.

  * `unmount_outro` (component.unmount.outro): the outros of TransitionsOf the content play, and the content and the promise wait for them;
  * `unmount_none` (component.unmount.outro-none): without such outros the content is gone and the promise is resolved when `unmount` returns;
  * `mount_intro` and `mount_no_intro` (component.mount.intro): what `mount` requests with the intro option true and false.
-/
import SvelteRender.Pkg15Components10Dynamic

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## The root -/

/-- The units of the root of a page. -/
def RootAt (S : UState F) (us : List IUnit) : Prop := S.tree = [.slot false us]

theorem root_at {P : Prog F} {S : UState F} {us : List IUnit} (h : RootAt S us) : At 0 (.prop 0) [] [P.root] P.tmpl [] S.tree [] [] us := by
  unfold RootAt at h; rw [h]; exact .here

theorem at_root {P : Prog F} {S : UState F} (f : Fit P.tmpl S) {us : List IUnit} (h : At 0 (.prop 0) [] [P.root] P.tmpl [] S.tree [] [] us) :
    RootAt S us := by
  have c := f.cf
  unfold RootAt
  generalize S.tree = t at h c
  unfold Prog.tmpl rootT at h c
  cases h with
  | @here rT ps sc us rest =>
    simp only [Cf] at c
    cases rest with
    | nil => rw [c.1]
    | cons a l => simp only [Cf] at c; exact c.2.2.2.elim
  | next h => cases h

/-- Before `unmount`: the root is shown, and it is the only unit. -/
def RootOn (p : Page F) : Prop :=
  p.prom = none ∧ p.S.var 0 = [0] ∧ ∃ g kids, RootAt p.S [.mk [0] .on g kids]

theorem all_one {us : List IUnit} {u : IUnit} (nd : (us.map IUnit.key).Nodup) (hu : u ∈ us) (h : ∀ w ∈ us, w.key = u.key) : us = [u] := by
  cases us with
  | nil => simp at hu
  | cons a l =>
    have ea := unit_eq nd (List.mem_cons_self ..) hu (h a (List.mem_cons_self ..))
    cases l with
    | nil => rw [ea]
    | cons b l =>
      have eb := unit_eq nd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hu (h b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rw [ea, eb] at nd
      simp at nd

/-- A flush for writes of state variables leaves the root variable. -/
theorem shift_lookup (ws : List (Nat × Val)) (env : List (Nat × Val)) : ((shift ws).reverse ++ env).lookup 0 = env.lookup 0 := by
  rw [List.lookup_append]
  have : (shift ws).reverse.lookup 0 = none := by
    rw [List.lookup_eq_none_iff]
    intro x hx
    rw [List.mem_reverse] at hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    simp
  rw [this]; rfl

theorem flush_var {P : Prog F} {S : UState F} (f : Fit P.tmpl S) (ws : List (Nat × Val)) :
    (flushC P.ctx P.tmpl S ws).var = (begun S ws).var := by
  obtain ⟨u1, u2, u3⟩ := updated_ok (ctx_noThrow P) f ws
  rw [flushC_eq f.doc.fl]
  exact (var_env (fin_shr (C := P.ctx) u1.fl u2).2.1.env).trans (var_env u3.keeps.env)

theorem frame_var {P : Prog F} {S : UState F} (f : Fit P.tmpl S) (T : F) : (MotionU.frame P.ctx S T).var = S.var :=
  var_env (frame_shr (C := P.ctx) T f.cf).2.1.env

theorem set_var0 {P : Prog F} {S : UState F} (f : Fit P.tmpl S) (ws : List (Nat × Val)) :
    (flushC P.ctx P.tmpl S (shift ws)).var 0 = S.var 0 := by
  rw [flush_var f]
  show (((shift ws).reverse ++ S.env).lookup 0).getD [] = _
  rw [shift_lookup]; rfl

theorem rootOn_step {P : Prog F} {p : Page F} (o : Ok P p) (h : RootOn p) (e : Event F) (he : (step P p e).prom = none) : RootOn (step P p e) := by
  obtain ⟨hp, hv, g, kids, hr⟩ := h
  have hv' : (step P p e).S.var 0 = [0] := by
    cases e with
    | set ws => exact (set_var0 o.fit ws).trans hv
    | frame T => exact (congrFun (frame_var o.fit T) 0).trans hv
    | unmount => rw [step_unmount, hp] at he; simp [Page.next] at he
  have m := step_mv P p e
  have f' := m.fit (ctx_noThrow P) o.fit
  refine ⟨he, hv', ?_⟩
  obtain ⟨us', a', hk⟩ := mv_keys (ctx_noThrow P) m o.fit (root_at hr) (by simp)
  have hcf := at_cf a' f'.cf
  obtain ⟨u, hu, ek, es⟩ := hcf.1.sel _ rfl [0] (by show keyOf ((step P p e).S.var 0) = _; rw [hv']; rfl)
  have : us' = [u] := all_one hcf.1.nd hu (fun w hw => by
    rw [ek]
    rcases hk w hw with h | ⟨u0, h0, h, _⟩
    · have h : some w.key = keyOf ((step P p e).S.var 0) := h
      rw [hv'] at h; exact Option.some.inj h
    · rw [List.mem_singleton] at h0; rw [h, h0]; rfl)
  obtain ⟨k, st, g', kids'⟩ := u
  have ek : k = [0] := ek
  have es : st = .on := es
  subst ek; subst es; subst this
  exact ⟨g', kids', at_root f' a'⟩

theorem prom_some {P : Prog F} : ∀ (es : List (Event F)) (p : Page F), p.prom.isSome = true → (es.foldl (step P) p).prom.isSome = true
  | [], _, h => h
  | e :: es, p, h => by
    refine prom_some es _ ?_
    cases e with
    | set ws => show ((if p.prom.isSome then _ else _ : Option Bool)).isSome = true; rw [h]; rfl
    | frame T => show ((if p.prom.isSome then _ else _ : Option Bool)).isSome = true; rw [h]; rfl
    | unmount => rw [step_unmount, ite_eq_left h]; exact h

/-- After `mount` the root is shown, with the only unit. -/
theorem mount_root (P : Prog F) (init : List (Nat × Val)) (intro : Bool) : (mountC P.ctx P.tmpl ((0, [0]) :: shift init) intro).var 0 = [0] ∧
    ∃ g kids, RootAt (mountC P.ctx P.tmpl ((0, [0]) :: shift init) intro) [.mk [0] .on g kids] := by
  have hC := ctx_noThrow P
  obtain ⟨a, b⟩ := mounting_ok hC P.tmpl ((0, [0]) :: shift init) intro
  have f0 : Fit P.tmpl (mountC P.ctx P.tmpl ((0, [0]) :: shift init) intro) := .mount hC _ _ _
  rw [mountC_eq] at f0 ⊢
  have hf : (start0 ((0, [0]) :: shift init) intro : UState F).failed = false := rfl
  have hv := Via.inst hC (T := fun _ => True) hf none [] (idsIn_true P.tmpl)
  have ev : (finish P.ctx (mounting P.ctx P.tmpl ((0, [0]) :: shift init) intro)).var 0 = [0] := by
    rw [var_env (fin_shr (C := P.ctx) a.fl b).2.1.env]
    refine (congrFun (var_env (Adds.intros hC (instC (start0 ((0, [0]) :: shift init) intro : UState F) none [] P.tmpl).2.2
      { (instC (start0 ((0, [0]) :: shift init) intro : UState F) none [] P.tmpl).1 with
        tree := (instC (start0 ((0, [0]) :: shift init) intro : UState F) none [] P.tmpl).2.1, ie := true } hv.f1).env) 0).trans ?_
    show ((instC (start0 ((0, [0]) :: shift init) intro : UState F) none [] P.tmpl).1).var 0 = _
    rw [var_env hv.keeps.env]; rfl
  refine ⟨ev, ?_⟩
  have et : ∃ kids, (mounting P.ctx P.tmpl ((0, [0]) :: shift init) intro).tree = [.slot false [.mk [0] .on none kids]] := by
    unfold mounting
    dsimp only
    rw [intros_tree]
    unfold Prog.tmpl rootT
    have h0 : (start0 ((0, [0]) :: shift init) intro : UState F).var (Ref.at [] (.prop 0)) = [0] := rfl
    simp only [instC, h0]
    exact ⟨_, rfl⟩
  obtain ⟨kids, et⟩ := et
  obtain ⟨us', a', l⟩ := fin_at (C := P.ctx) a.fl (root_at (P := P) et)
  obtain ⟨kids', h1, -, -⟩ := l.on [0] none kids (List.mem_singleton.mpr rfl)
  have : us' = [_] := all_one (at_cf a' f0.cf).1.nd h1 (fun w hw => by
    obtain ⟨u, hu, e, -⟩ := l.back w hw
    rw [List.mem_singleton] at hu; rw [e, hu]; rfl)
  subst this
  exact ⟨none, kids', at_root f0 a'⟩

theorem rootOn_run (P : Prog F) (init : List (Nat × Val)) (intro : Bool) (es : List (Event F)) (h : (run P init intro es).prom = none) :
    RootOn (run P init intro es) := by
  unfold run at h ⊢
  have f0 : Fit P.tmpl (mountC P.ctx P.tmpl ((0, [0]) :: shift init) intro) := .mount (ctx_noThrow P) _ _ _
  have o0 : Ok P (mounted P init intro) := ok_next _ _ _ f0 (.mount (ctx_noThrow P) _ _ _)
  have h0 : RootOn (mounted P init intro) := ⟨rfl, mount_root P init intro⟩
  suffices H : ∀ (es : List (Event F)) (p : Page F), Ok P p → RootOn p → (es.foldl (step P) p).prom = none → RootOn (es.foldl (step P) p) from H es _ o0 h0 h
  intro es
  induction es with
  | nil => exact fun p _ h _ => h
  | cons e es ih =>
    intro p o hr hp
    refine ih _ (step_ok o e) (rootOn_step o hr e ?_) hp
    cases hq : (step P p e).prom with
    | none => rfl
    | some b =>
      have := prom_some (P := P) es (step P p e) (by rw [hq]; rfl)
      have hp : (es.foldl (step P) (step P p e)).prom = none := hp
      rw [hp] at this; cases this

/-- After `unmount`: the root variable is empty, `q` is the only removal in the slot of the root, and the promise is
    resolved iff the slot is empty. -/
def RootOff (P : Prog F) (q : Nat) (L : List Nat) (p : Page F) : Prop :=
  p.S.var 0 = [] ∧ Stage 0 (.prop 0) [] [P.root] P.tmpl [] [] [0] q L p.S ∧ p.prom = some (rootGone p.S) ∧
    ∃ us, RootAt p.S us ∧ ∀ u ∈ us, u.key = [0] ∧ u.st = .leaving q

theorem rootOff_step {P : Prog F} {q L} {p : Page F} (o : Ok P p) (h : RootOff P q L p) (e : Event F) : RootOff P q L (step P p e) := by
  obtain ⟨hv, st, hp, us, hr, hu⟩ := h
  have hv' : (step P p e).S.var 0 = [] := by
    cases e with
    | set ws => exact (set_var0 o.fit ws).trans hv
    | frame T => exact (congrFun (frame_var o.fit T) 0).trans hv
    | unmount => rw [step_unmount, ite_eq_left (by rw [hp]; rfl)]; exact hv
  have m := step_mv P p e
  have f' := m.fit (ctx_noThrow P) o.fit
  refine ⟨hv', ?_, ?_, ?_⟩
  · exact stage_step (ctx_noThrow P) m o.fit st (by simp) (by show (step P p e).S.var 0 ≠ _; rw [hv']; simp)
  · cases e with
    | set ws => show (if p.prom.isSome then _ else _ : Option Bool) = _; rw [ite_eq_left (by rw [hp]; rfl)]; rfl
    | frame T => show (if p.prom.isSome then _ else _ : Option Bool) = _; rw [ite_eq_left (by rw [hp]; rfl)]; rfl
    | unmount => rw [step_unmount, ite_eq_left (by rw [hp]; rfl)]; exact hp
  · obtain ⟨us', a', hk⟩ := mv_keys (ctx_noThrow P) m o.fit (root_at hr) (by simp)
    refine ⟨us', at_root f' a', fun w hw => ?_⟩
    rcases hk w hw with h | ⟨u0, h0, h1, h2⟩
    · have h : some w.key = keyOf ((step P p e).S.var 0) := h
      rw [hv'] at h; cases h
    · obtain ⟨k0, s0⟩ := hu u0 h0
      exact ⟨h1.trans k0, (h2 (by rw [s0]; simp)).trans s0⟩

theorem rootOff_doc {P : Prog F} {q L} {p : Page F} (o : Ok P p) (h : RootOff P q L p) :
    (Playing p.S q → p.prom = some false ∧ ∀ i ∈ L, i ∈ p.S.els ∧ i ∉ tds p.S) ∧
    (¬ Playing p.S q → p.prom = some true ∧ p.S.els = [] ∧ ∀ i ∈ L, (tds p.S).count i = 1) := by
  obtain ⟨hv, st, hp, us, hr, hu⟩ := h
  have d := stage_doc o st
  refine ⟨fun h => ⟨?_, d.1 h⟩, fun h => ?_⟩
  · rw [playing_iff o.fit o.hn st.1] at h
    obtain ⟨-, -, us2, a2, x⟩ := st
    have e2 := at_root o.fit a2
    unfold RootAt at hr e2
    rw [hr] at e2
    simp only [List.cons.injEq, INode.slot.injEq, true_and, and_true] at e2
    subst e2
    rcases x with ⟨_, g, kids, hm, _⟩ | ⟨h2, _⟩
    · rw [hp]
      unfold rootGone
      rw [hr]
      cases us with
      | nil => simp at hm
      | cons a l => rfl
    · rw [h] at h2; cases h2
  · have : us = [] := by
      cases us with
      | nil => rfl
      | cons u l =>
        exfalso
        apply h
        rw [playing_iff o.fit o.hn st.1, o.fit.pend q]
        unfold RootAt at hr
        rw [hr]
        obtain ⟨k, s, g, kids⟩ := u
        have hs : s = .leaving q := (hu _ (List.mem_cons_self ..)).2
        subst hs
        simp [remsL, remsU, stOwner]
    subst this
    unfold RootAt at hr
    refine ⟨by rw [hp]; unfold rootGone; rw [hr], ?_, fun i hi => (d.2 h i hi).2⟩
    rw [List.eq_nil_iff_forall_not_mem]
    intro i hi
    have := (o.fit.doc.els.mem i).mp hi
    rw [hr] at this
    simp [itL, itU] at this

/-- **component.unmount.outro.** `unmount` with `outro: true` on a page that has not been unmounted requests exactly the outros of
    TransitionsOf the content of the root (`outrosOf`, `mem_outrosOf`): those of the global transitions, and of the local transitions of the
    elements that no block encloses. After any further events, while one of them has not finished, everything that was shown is in the
    document, the content of nested blocks included, and the promise is pending. When all have finished, the document has no
    element, the teardown of each element has run once, and the promise is resolved. -/
theorem unmount_outro (P : Prog F) (init : List (Nat × Val)) (intro : Bool) (es : List (Event F)) (hm : (run P init intro es).prom = none) :
    let p := run P init intro es
    ∃ q, runsTo (run P init intro (es ++ [.unmount])).S q = outrosOf p.S p.S.tree q ∧
      ∀ es', let p' := run P init intro (es ++ .unmount :: es')
        (Playing p'.S q → p'.prom = some false ∧ ∀ i ∈ liveL p.S.tree, i ∈ p'.S.els ∧ i ∉ tds p'.S) ∧
        (¬ Playing p'.S q → p'.prom = some true ∧ p'.S.els = [] ∧ ∀ i ∈ liveL p.S.tree, (tds p'.S).count i = 1) := by
  have o := run_ok P init intro es
  have o' := run_ok P init intro (es ++ [.unmount])
  obtain ⟨hp, hv, g, kids, hr⟩ := rootOn_run P init intro es hm
  have ep : run P init intro (es ++ [.unmount]) = step P (run P init intro es) .unmount := by rw [run_append]; rfl
  have es2 : ∀ es', run P init intro (es ++ .unmount :: es') = es'.foldl (step P) (step P (run P init intro es) .unmount) := by
    intro es'; rw [run_append]; rfl
  have e1 : step P (run P init intro es) .unmount =
      (run P init intro es).next (flushC P.ctx P.tmpl (run P init intro es).S [(0, [])]) true := by
    rw [step_unmount, hp]; rfl
  have m := step_mv P (run P init intro es) .unmount
  have hv' : (step P (run P init intro es) .unmount).S.var 0 = [] := by
    rw [e1]; exact congrFun (flush_var o.fit [(0, [])]) 0
  obtain ⟨q, -, hq, st, us', a', hl⟩ := mv_switch (ctx_noThrow P) m o.fit (root_at hr) (by simp) (List.mem_singleton.mpr rfl)
    (by show (step P (run P init intro es) .unmount).S.var 0 ≠ _; rw [hv']; simp)
  have et : tOfL (run P init intro es).S true (run P init intro es).S.tree = tOfL (run P init intro es).S true kids := by
    unfold RootAt at hr; rw [hr]; simp [tOfL, tOfU]
  have el : liveL (run P init intro es).S.tree = liveL kids := by
    unfold RootAt at hr; rw [hr]; simp [liveL, liveU]
  refine ⟨q, by rw [ep, hq]; unfold outrosOf; rw [et], fun es' => ?_⟩
  have o1 := step_ok o .unmount
  have h1 : RootOff P q (liveL kids) (step P (run P init intro es) .unmount) := by
    refine ⟨hv', st, by rw [e1]; rfl, us', at_root o1.fit a', fun u hu => ?_⟩
    obtain ⟨us2, a2, hk⟩ := mv_keys (ctx_noThrow P) m o.fit (root_at hr) (by simp)
    have x1 := at_root o1.fit a2
    have x2 := at_root o1.fit a'
    unfold RootAt at x1 x2
    rw [x1] at x2
    simp only [List.cons.injEq, INode.slot.injEq, true_and, and_true] at x2
    subst x2
    have ek : u.key = [0] := by
      rcases hk u hu with h | ⟨u0, h0, h, _⟩
      · have h : some u.key = keyOf ((step P (run P init intro es) .unmount).S.var 0) := h
        rw [hv'] at h; cases h
      · rw [List.mem_singleton] at h0; rw [h, h0]; rfl
    exact ⟨ek, hl u hu ek⟩
  dsimp only
  rw [es2 es', el]
  suffices H : ∀ (es : List (Event F)) (p : Page F), Ok P p → RootOff P q (liveL kids) p → Ok P (es.foldl (step P) p) ∧ RootOff P q (liveL kids) (es.foldl (step P) p) by
    obtain ⟨a, b⟩ := H es' _ o1 h1
    exact rootOff_doc a b
  intro es
  induction es with
  | nil => exact fun p o h => ⟨o, h⟩
  | cons e es ih => exact fun p o h => ih _ (step_ok o e) (rootOff_step o h e)

/-- **component.unmount.outro-none.** When TransitionsOf the content of the root has no directive with an outro, then right after the call of
    `unmount` with `outro: true`, before any frame, the document has no element, the teardown of each element that was shown has run once, and the promise
    is resolved. -/
theorem unmount_none (P : Prog F) (init : List (Nat × Val)) (intro : Bool) (es : List (Event F)) (hm : (run P init intro es).prom = none)
    (hn : ∀ m b y, Pkg13Transitions02.Holds (run P init intro es).S.tree b m → (run P init intro es).S.mgr? m = some y →
      (y.dir.global = true ∨ b = false) → y.dir.isOut = false) :
    let p' := run P init intro (es ++ [.unmount])
    p'.S.els = [] ∧ p'.prom = some true ∧ ∀ i ∈ liveL (run P init intro es).S.tree, (tds p'.S).count i = 1 := by
  obtain ⟨q, hq, h⟩ := unmount_outro P init intro es hm
  have h2 := (h []).2
  have : ¬ Playing (run P init intro (es ++ [.unmount])).S q := by
    rintro ⟨x, hx, hp, -⟩
    have h1 : sig x ∈ runsTo (run P init intro (es ++ [.unmount])).S q := by
      unfold runsTo
      rw [List.mem_filter]
      exact ⟨List.mem_map_of_mem hx, by simp [sig, hp]⟩
    rw [hq, mem_outrosOf] at h1
    obtain ⟨m, b, y, a1, a2, a3, a4, -⟩ := h1
    rw [hn m b y a1 a2 a3] at a4; cases a4
  obtain ⟨a, b, c⟩ := h2 this
  exact ⟨b, a, c⟩

end SvelteRender.Pkg15Components10
