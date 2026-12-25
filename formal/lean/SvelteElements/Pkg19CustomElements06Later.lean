/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the `children` value over programs
  (ce.slot.children).

  * `children_stored`: without `Provided`, the stored value is passed as it is, truthy or falsy;
  * `children_later`: once provided, the slot snippet is the `children` prop of every later instance,
    after any program that does not write `children`.
-/
import SvelteElements.Pkg19CustomElements06Props

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteElements.Pkg19CustomElements03
open SvelteRender.Comp (CMap)

variable {K W F V : Type} [DecidableEq K] [Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [OrderedRing F] [DecidableEq F] [DecidableLT F]
  {C : Hosted K W F V} {O : Oracle V} {el : Nat} {outer : List (Option (CMap K W))}

/-- ce.slot.children, "otherwise": when the condition does not hold, a stored `children` value, truthy
    or falsy, is the `children` prop of the new instance: no snippet replaces it, whatever child
    nodes the host has and also without a default `slot` element. -/
theorem children_stored {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) {i : Inst (HV V)} (hy : y.p.h.inst = some i)
    (hn : ¬ Provided C x) {v : V} (hs : getAttr "children" x.p.h.data = some (.js v))
    (hu : O.isUndefined v = false) : getAttr "children" i.props = some (.js v) := by
  obtain ⟨hd', h1, _, h3, _⟩ := create_props hc hi h hy
  unfold dataStep at h1
  obtain ⟨ds, b1, b2⟩ := except_bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq] at b2
  have e1 : getAttr "children" hd'.data = some (.js v) := by
    rw [← b2]
    refine (adopt_keeps (liftO O) "children" C.P.defs _ _
      (initialDataL_keeps C.P (liftO O) "children" _ _ _ _ b1 ?_)).1
    exact (slotsStep_data.2 hn (fun n e => by rw [hs] at e; cases e) "children").trans hs
  exact (initRecord_spec C.P (liftO O) "children" _ _ _ h3).1 _ hu e1

/-- The operations that write no value under the name `children`: neither a property, nor an
    attribute, nor an assignment of the component. -/
def keepsChildren : EOp V → Bool
  | .attr .. | .setProp .. | .assign .. => false
  | _ => true

/-- The slot snippet is stored, and it is the `children` prop of the instance if there is one, with
    the value that a declared `children` prop has. -/
structure HasSnippet (C : Hosted K W F V) (O : Oracle V) (x : EHost K W F V) : Prop where
  stored : getAttr "children" x.p.h.data = some (.slot "default")
  prop : ∀ i, x.p.h.inst = some i → getAttr "children" i.props = some (.slot "default") ∧
    cur (instComp C.P x.p.bound) (liftO O) i "children" = .slot "default"

theorem HasSnippet.congr {x y : EHost K W F V} (h : HasSnippet C O x) (h1 : y.p.h.data = x.p.h.data)
    (h2 : y.p.h.inst = x.p.h.inst) (h3 : y.p.bound = x.p.bound) : HasSnippet C O y :=
  ⟨by rw [h1]; exact h.stored, by rw [h2, h3]; exact h.prop⟩

theorem HasSnippet.flush {x : EHost K W F V} (h : HasSnippet C O x) {p : PHost (HV V)}
    (hf : flushP C.P (liftO O) x.p = .ok p) : HasSnippet C O { x with p } := by
  obtain ⟨hf, hb⟩ := Pkg19CustomElements04.flushP_ok hf
  cases hi : x.p.h.inst with
  | none =>
    have := (Pkg19CustomElements04.flush_frame _ _ _ _ hf).2.2.2.2 hi
    exact h.congr (congrArg _ this) (congrArg _ this) hb
  | some i =>
    obtain ⟨_, ⟨j, z1, z2, _, _, z5⟩, _⟩ := flush_reflects _ _ _ _ i hi hf
    obtain ⟨p1, p2⟩ := h.prop i hi
    have hcur : cur (instComp C.P x.p.bound) (liftO O) j "children" = .slot "default" := (z5 _).trans p2
    refine ⟨?_, ?_⟩
    · rcases flush_data _ _ _ _ i j hi z1 hf "children" with r | r
      · exact r.trans h.stored
      · exact r.trans (congrArg some hcur)
    · intro k hk
      cases (show some j = some k from z1.symm.trans hk)
      exact ⟨by rw [z2]; exact p1, by show cur (instComp C.P p.bound) _ _ _ = _; rw [hb]; exact hcur⟩

theorem HasSnippet.flushLive {x : EHost K W F V} (h : HasSnippet C O x) : HasSnippet C O (flushLive C x) := by
  unfold Pkg19CustomElements06.flushLive
  split
  · exact h
  · exact h.congr rfl rfl rfl

theorem schedule_same (h : Host V) : (schedule h).data = h.data ∧ (schedule h).inst = h.inst := by
  unfold schedule; split <;> exact ⟨rfl, rfl⟩

theorem HasSnippet.touch {x : EHost K W F V} (h : HasSnippet C O x) (f : Live K W F V → Live K W F V) :
    HasSnippet C O (touch x f) := by
  unfold Pkg19CustomElements06.touch
  split
  · exact h
  · exact h.congr (schedule_same _).1 (schedule_same _).2 rfl

theorem HasSnippet.create {x y : EHost K W F V} (h : HasSnippet C O x) (hy : createE C O x = .ok y) :
    HasSnippet C O y := by
  cases hc : x.p.h.connected && x.p.h.inst.isNone with
  | false => rw [createE_noop hc hy]; exact h
  | true =>
    obtain ⟨c1, c2⟩ := (Bool.and_eq_true _ _).mp hc
    have c2 : x.p.h.inst = none := by simpa using c2
    have hn : ¬ Provided C x := by
      intro ⟨_, _, q⟩
      have := q _ h.stored; cases this
    have hst : getAttr "children" (slotsStep C x).2 = some (.slot "default") := by
      rw [slotsStep_data.2 hn (fun n e => by rw [h.stored] at e; cases e; rfl)]; exact h.stored
    cases hyi : y.p.h.inst with
    | some i =>
      obtain ⟨a, b, _, d⟩ := slot_reaches c1 c2 hy hyi hst
      exact ⟨d, fun j hj => by rw [hyi] at hj; cases hj; exact ⟨a, b⟩⟩
    | none =>
      refine ⟨?_, fun i hi => by rw [hyi] at hi; cases hi⟩
      obtain ⟨hd, h1, hcase⟩ := createE_cases c1 c2 hy
      rcases hcase with ⟨evs, e, _, rfl⟩ | ⟨ms, mo, p, _, hp, rfl⟩
      · unfold dataStep at h1
        obtain ⟨ds, b1, b2⟩ := except_bind_ok h1
        simp only [pure, Except.pure, Except.ok.injEq] at b2
        show getAttr "children" hd.data = _
        rw [← b2]
        exact (adopt_keeps (liftO O) "children" C.P.defs _ _
          (initialDataL_keeps C.P (liftO O) "children" _ _ _ _ b1 hst)).1
      · exfalso
        obtain ⟨_, _, _, _, _, _, _, c5, _⟩ :=
          Pkg19CustomElements04.create_any C.P (liftO O) (withData x.p (slotsStep C x).2) p c2 c1 hp
        have hev : ∀ (t : Target) (g : Nat) (v : EHost K W F V), (insertAt t g v).p = v.p := by
          intro t g v; cases t <;> rfl
        rw [hev] at hyi
        exact absurd (c5.symm.trans hyi) (by simp)

theorem HasSnippet.step {x y : EHost K W F V} (h : HasSnippet C O x) (op : EOp V)
    (hk : keepsChildren op = true) (hs : stepE C O x op = .ok y) : HasSnippet C O y := by
  cases op with
  | attr _ _ | setProp _ _ | assign _ _ => cases hk
  | append _ | removeChild _ | disconnect =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at hs; subst hs; exact h.congr rfl rfl rfl
  | connect =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at hs; subst hs
    refine h.congr ?_ ?_ rfl <;> (unfold connectP connect; dsimp only; split <;> rfl)
  | key _ _ | write _ _ =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at hs; subst hs; exact h.touch _
  | read n =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at hs; subst hs
    unfold readPropP readProp
    split
    · rename_i i _ hi
      split
      · refine ⟨h.stored, fun j hj => ?_⟩
        cases hj
        obtain ⟨p1, p2⟩ := h.prop i hi
        exact ⟨by rw [(evalProp_props _ _ i n).1]; exact p1, by
          show cur (instComp C.P x.p.bound) _ _ _ = _; rw [cur_evalProp]; exact p2⟩
      · exact h
    · exact h
  | flushSync =>
    obtain ⟨p, hp, hs⟩ := except_bind_ok hs
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    have h' : HasSnippet C O { x with p := { x.p with h := { x.p.h with queue := x.p.h.queue.filter (· != .flush) } } } :=
      h.congr rfl rfl rfl
    exact (h'.flush (Pkg19CustomElements04.flushSyncP_ok hp)).flushLive
  | micro =>
    simp only [stepE] at hs
    split at hs
    · simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs; exact h
    · rename_i t ts _
      have h' : HasSnippet C O { x with p := { x.p with h := { x.p.h with queue := ts } } } := h.congr rfl rfl rfl
      cases t with
      | create => exact h'.create hs
      | destroy =>
        simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
        unfold destroyE
        split
        · have hd : ∀ (t : Target) (g : Nat) (u : EHost K W F V), (removeFrom t g u).p = u.p := by
            intro t g u; cases t <;> rfl
          refine ⟨?_, ?_⟩ <;> rw [hd]
          · show getAttr "children" (destroy _).data = _
            unfold destroy; split <;> exact h.stored
          · intro i hi
            revert hi
            show (destroy _).inst = some i → _
            unfold destroy; split
            · intro hi; cases hi
            · exact h.prop i
        · exact h'
      | flush =>
        obtain ⟨p, hp, hs⟩ := except_bind_ok hs
        simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
        exact (h'.flush hp).flushLive

/-- ce.slot.children over programs: an instance is created while the slot snippet is provided. After any
    program that writes no `children` value itself (connections, disconnections, microtasks and
    flushes in any interleaving, failed creations, added and removed child nodes, writes of the
    component to its state), the snippet is still stored, and the instance there is then, the
    same one or one created on a later connection, has it as its `children` prop. -/
theorem children_later {x y z : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) (hy : y.p.h.inst.isSome = true)
    (hp : Provided C x) (ops : List (EOp V)) (hk : ops.all keepsChildren = true)
    (hz : runE C O y ops = .ok z) : HasSnippet C O z := by
  have h0 : HasSnippet C O y := by
    obtain ⟨i, hy⟩ := Option.isSome_iff_exists.mp hy
    obtain ⟨a, b, d⟩ := children_passed hc hi h hy hp
    exact ⟨d, fun j hj => by rw [hy] at hj; cases hj; exact ⟨a, b⟩⟩
  clear h hy hc hi hp
  induction ops generalizing y with
  | nil =>
    simp only [runE, pure, Except.pure, Except.ok.injEq] at hz
    subst hz; exact h0
  | cons op ops ih =>
    obtain ⟨u, h1, h2⟩ := except_bind_ok hz
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact ih hk.2 h2 (h0.step op hk.1 h1)

end SvelteElements.Pkg19CustomElements06
