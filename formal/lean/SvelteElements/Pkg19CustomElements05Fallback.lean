/-
  Annex D.12 (SvelteElements), package "19-custom-elements-05": fallback expressions whose value
  changes (props.fallback.reactive, sec-fallbackvalue), as in `let { b = base } = $props()` with a
  state variable `base`, or `let { a, b = a + 1 } = $props()`.

  In `Pkg19CustomElements05.lean` a component gives each prop one fallback value. Here a program can
  also change the signals that the fallback expressions read: `changeFallbacks` is that change for the
  instance, and `withFallbacks` is the component with the new values. `ReachF` are the states of the
  programs that mix such changes with the steps of `EStep`, and `reachF_inv` extends the invariant to
  them, so that ce.compile.accessor-fallback speaks of the fallback value at the time of the assignment.
-/
import SvelteElements.Pkg19CustomElements05Effects

namespace SvelteElements.Pkg19CustomElements05

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements04

variable {V : Type}

/-- The component after a change of what its fallback expressions read, which now have the values `g`:
    the derived of a fallback keeps the value that it holds when the new one is StrictEquals-equal
    (sec-fallbackvalue step 3, sec-evaluatederived, props.fallback.memo). -/
def EComp.withFallbacks (K : EComp V) (O : Oracle V) (g : String → V) : EComp V :=
  { K with fallback := fun n => (K.fallback n).map fun a => if O.sameValue a (g n) then a else g n }

/-- Whether the change to `g` is one for the declared prop `n` of an instance: its value in the props
    record is undefined and the value of its fallback expression changes. -/
def fallbackChanges (K : EComp V) (O : Oracle V) (g : String → V) (i : Inst V) (n : String) : Bool :=
  (match getAttr n i.props with | some v => O.isUndefined v | none => true) &&
    (K.fallback n).any fun a => !O.sameValue a (g n)

/-- The instance after that change: the props that use their fallback are out of date, and the
    microtask flush is scheduled (props.fallback.reactive). A prop with a value in the props record does
    not depend on its fallback. -/
def changeFallbacks (K : EComp V) (O : Oracle V) (g : String → V) (z : ESt V) : ESt V :=
  match z.x.h.inst with
  | none => z
  | some i =>
    match K.declared.filter (fallbackChanges K O g i) with
    | [] => z
    | ns =>
      let h := schedule { z.x.h with inst := some { i with stale := ns ++ i.stale } }
      { z with x := { z.x with h := h } }

/-- The states, each with the component at that time, of the programs that mix the steps of `EStep`
    with changes of the fallback values, in runes mode (the initializer of `export let` is evaluated
    once, sec-createlegacyprop). -/
inductive ReachF (O : Oracle V) : EComp V → ESt V → Prop where
  | start {K z} : Reach O K z → ReachF O K z
  | step {K z s z'} : ReachF O K z → stepE K O z s = .ok z' → ReachF O K z'
  | change {K z} (g : String → V) : ReachF O K z → K.runes = true →
      ReachF O (K.withFallbacks O g) (changeFallbacks K O g z)

/-- A prop that the change does not concern has the same value from the props record. -/
theorem instGet_withFallbacks (K : EComp V) (O : Oracle V) (g : String → V) (b : List String)
    (i : Inst V) (n : String) (h : fallbackChanges K O g i n = false) :
    instGet (instComp (K.withFallbacks O g).toPComp b) O i.props n =
      instGet (instComp K.toPComp b) O i.props n := by
  have hf : ((K.fallback n).any fun a => !O.sameValue a (g n)) = false →
      (instComp (K.withFallbacks O g).toPComp b).fallback n = (instComp K.toPComp b).fallback n := by
    intro ha
    show (if !K.runes && b.contains n then none else
      (K.fallback n).map fun a => if O.sameValue a (g n) then a else g n) =
        if !K.runes && b.contains n then none else K.fallback n
    cases hk : K.fallback n with
    | none => rfl
    | some a =>
      rw [hk] at ha
      have : O.sameValue a (g n) = true := by simpa using ha
      simp [this]
  unfold fallbackChanges at h
  unfold instGet
  cases hp : getAttr n i.props with
  | none =>
    rw [hp] at h
    simp only [Bool.true_and] at h
    dsimp only; rw [hf h]
  | some v =>
    rw [hp] at h
    dsimp only at h ⊢
    cases hu : O.isUndefined v with
    | false => rfl
    | true =>
      rw [hu, Bool.true_and] at h
      rw [hf h]

/-- What the change does to an instance: which props are out of date, and nothing else but the queue. -/
theorem changeFallbacks_spec (K : EComp V) (O : Oracle V) (g : String → V) (z : ESt V) :
    (changeFallbacks K O g z).x.bound = z.x.bound ∧ (changeFallbacks K O g z).x.h.own = z.x.h.own ∧
      (changeFallbacks K O g z).x.h.nextGen = z.x.h.nextGen ∧ (changeFallbacks K O g z).ver = z.ver ∧
      (changeFallbacks K O g z).log = z.log ∧ (changeFallbacks K O g z).exps = z.exps ∧
      (z.x.h.inst = none → changeFallbacks K O g z = z) ∧
      ∀ i, z.x.h.inst = some i →
        (changeFallbacks K O g z).x.h.inst =
          some { i with stale := K.declared.filter (fallbackChanges K O g i) ++ i.stale } ∧
        (Task.flush ∉ (changeFallbacks K O g z).x.h.queue →
          K.declared.filter (fallbackChanges K O g i) = [] ∧ Task.flush ∉ z.x.h.queue) := by
  unfold changeFallbacks
  cases hi : z.x.h.inst with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun i h => by cases h⟩
  | some i =>
    dsimp only
    split
    · rename_i hn
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), fun j hj => ?_⟩
      cases hj
      rw [hn]; exact ⟨hi, fun h => ⟨rfl, h⟩⟩
    · obtain ⟨_, _, s3, s4, _, s6⟩ := schedule_frame { z.x.h with
        inst := some { i with stale := K.declared.filter (fallbackChanges K O g i) ++ i.stale } }
      refine ⟨rfl, s3, s6, rfl, rfl, rfl, (fun h => by cases h), fun j hj => ?_⟩
      cases hj
      exact ⟨s4, fun h => absurd (flush_mem_schedule (V := V) _) h⟩

/-- The value of a declared prop after the change: a prop that uses its fallback has the new one, any
    other prop the value that it had, also a value that was assigned locally. -/
theorem valOf_changeFallbacks (K : EComp V) (O : Oracle V) (g : String → V) (b : List String)
    (i : Inst V) (n : String) (hn : n ∈ K.declared) (hc : ∃ c, getAttr n i.cache = some c) :
    valOf (K.withFallbacks O g) O b
        { i with stale := K.declared.filter (fallbackChanges K O g i) ++ i.stale } n =
      if fallbackChanges K O g i n then instGet (instComp (K.withFallbacks O g).toPComp b) O i.props n
      else valOf K O b i n := by
  obtain ⟨c, hc⟩ := hc
  unfold valOf cur
  dsimp only
  cases h : fallbackChanges K O g i n with
  | true =>
    have : (K.declared.filter (fallbackChanges K O g i) ++ i.stale).contains n = true :=
      List.contains_iff_mem.mpr (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hn, h⟩)))
    rw [this]; rfl
  | false =>
    have : (K.declared.filter (fallbackChanges K O g i) ++ i.stale).contains n = i.stale.contains n := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_append]
      refine ⟨fun h' => h'.elim (fun h' => ?_) id, .inr⟩
      rw [(List.mem_filter.mp h').2] at h; cases h
    rw [this, instGet_withFallbacks K O g b i n h, hc]
    simp

/-- A change of the fallback values keeps the invariant. -/
theorem changeFallbacks_inv (K : EComp V) (O : Oracle V) (g : String → V) (z : ESt V)
    (hz : EInv K O z) : EInv (K.withFallbacks O g) O (changeFallbacks K O g z) := by
  obtain ⟨c1, c2, c3, c4, c5, _, c7, c8⟩ := changeFallbacks_spec K O g z
  cases hi : z.x.h.inst with
  | none =>
    rw [c7 hi]
    have no : ∀ {i : Inst V} {p : Prop}, z.x.h.inst = some i → p := fun h => by rw [hi] at h; cases h
    exact ⟨⟨fun _ h => no h, hz.own, hz.ownE, fun _ h => no h, hz.gens, fun _ h => no h⟩, fun _ h => no h⟩
  | some i =>
    obtain ⟨d1, d2⟩ := c8 i hi
    obtain ⟨o1, o2⟩ := hz.inst i hi
    refine ⟨⟨fun j hj => ?_, ?_, ?_, fun j hj n hn => ?_, ?_, fun j hj => ?_⟩, fun j hj hq => ?_⟩
    · rw [d1] at hj; cases hj
      rw [c1, c3]
      exact ⟨⟨o1.cached, o1.held, o1.rest⟩, o2⟩
    · rw [c2]; exact hz.own
    · rw [c2]; exact hz.ownE
    · rw [d1] at hj; cases hj
      rw [c1] at hn ⊢
      obtain ⟨s1, s2⟩ := hz.sync i hi n hn
      refine ⟨s1, ?_⟩
      have hd : n ∈ K.declared := (isDeclared_iff K.toComp n).mp s1
      have hv := valOf_changeFallbacks K O g z.x.bound i n hd (o1.cached n hd)
      unfold valOf at hv
      rw [hv]
      cases h : fallbackChanges K O g i n with
      | true => exact .inl rfl
      | false =>
        show Agree O _ (instGet _ O i.props n)
        rw [instGet_withFallbacks K O g z.x.bound i n h]; exact s2
    · rw [c5, c3]; exact hz.gens
    · rw [d1] at hj; cases hj
      rw [c4, c5]; exact hz.eff i hi
    · rw [d1] at hj; cases hj
      obtain ⟨e1, e2⟩ := d2 hq
      have hc := hz.clean i hi e2
      rw [c1]
      refine ⟨fun n hn => ?_, hc.changed, hc.rest, fun n hn => ?_⟩
      · show (K.declared.filter (fallbackChanges K O g i) ++ i.stale).contains n = false
        rw [e1]; exact hc.fresh n hn
      · have hf : fallbackChanges K O g i n = false := by
          cases h : fallbackChanges K O g i n with
          | false => rfl
          | true =>
            have : n ∈ K.declared.filter (fallbackChanges K O g i) := List.mem_filter.mpr ⟨hn, h⟩
            rw [e1] at this; simp at this
        have hv := valOf_changeFallbacks K O g z.x.bound i n hn (o1.cached n hn)
        rw [hf] at hv
        unfold valOf at hv
        rw [hv]; exact hc.shown n hn

/-- Every state that a program reaches, also one that changes the fallback values, satisfies the
    invariant. -/
theorem reachF_inv (O : Oracle V) (E : EqLaws O) (K : EComp V) (z : ESt V) (h : ReachF O K z) :
    EInv K O z := by
  induction h with
  | start h => exact reach_inv O E _ _ h
  | step _ hs ih => exact stepE_inv _ O E _ _ _ ih hs
  | change g _ _ ih => exact changeFallbacks_inv _ O g _ ih

end SvelteElements.Pkg19CustomElements05
