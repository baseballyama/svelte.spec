/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-05: the requirements of sec-sveltedate
  stated on the program and its observations only. The theorems of Pkg20StdlibReactivity05Proofs.lean
  mention the state of the model (`past`, `recs`, `rxs`, the time value); here

  * `dateAfter` is the time value of a plain `Date` on which the same writing methods are called,
  * `readers` lists the reactions that a program starts, with their reads and whether they are live,
  * `lastRun` is what a reaction saw in its last run, read off the observations (`Ev`).

  `shared_observed` is lib.reactivity.date.shared and lib.reactivity.date.coercion, and
  `read_between_observed` is lib.reactivity.date.getter-read-between.
-/
import SvelteStdlib.Pkg20StdlibReactivity05Proofs

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity05

open SDate

variable {T R M A N X : Type} [DecidableEq M]

/-! ### The program and its observations -/

/-- The time value of a plain `Date` with time value `t` after one operation (ECMA-262): a writing
    method sets it unless it throws. -/
def dateStep (H : Host T R M A N X) (t : T) : WOp M A N → T
  | .set n as => match H.setter n as t with
    | .ok (t', _) => t'
    | .error _ => t
  | _ => t

/-- The time value of a plain `Date` with time value `t` after the writing methods of a program. -/
def dateAfter (H : Host T R M A N X) (t : T) (ops : List (WOp M A N)) : T := ops.foldl (dateStep H) t

/-- The reactions after one operation: their reads, and whether they were not destroyed. -/
def readersStep (rs : List (List (Rd M A) × Bool)) : WOp M A N → List (List (Rd M A) × Bool)
  | .start _ reads => rs ++ [(reads, true)]
  | .destroy i => rs.mapIdx fun j p => if j = i then (p.1, false) else p
  | _ => rs

/-- The reactions that a program starts, in order. -/
def readers (ops : List (WOp M A N)) : List (List (Rd M A) × Bool) := ops.foldl readersStep []

/-- What the reaction `i` saw last, given one more observation. -/
def lastStep (i : Nat) (acc : Option (List R)) : Ev R X → Option (List R)
  | .flush runs => match runs[i]? with
    | some (some vs) => some vs
    | _ => acc
  | _ => acc

/-- The results of the last run of the reaction `i` in a list of observations. -/
def lastRun (i : Nat) (log : List (Ev R X)) : Option (List R) := log.foldl (lastStep i) none

theorem lastRun_snoc (i : Nat) (log : List (Ev R X)) (e : Ev R X) :
    lastRun i (log ++ [e]) = lastStep i (lastRun i log) e := by simp [lastRun]

/-! ### The model agrees with them -/

/-- The date and the reactions of a program state are those of the program, and its observations hold
    what each reaction recorded. -/
structure OInv (w : W T R M A X) (t : T) (rs : List (List (Rd M A) × Bool)) : Prop where
  time : w.d.base.time = t
  rxs : w.rxs.map (fun ρ => (ρ.reads, ρ.live)) = rs
  last : ∀ i ρ, w.rxs[i]? = some ρ → ρ.ran = true → lastRun i w.log = some (ρ.recs.map Rec.val)

theorem flushOne_none {H : Host T R M A N X} (σ : DSt T R M) (k : Nat) (ρ : Rx R M A)
    (h : (flushOne H .fixed σ k ρ).2.2 = none) : (flushOne H .fixed σ k ρ).2.1 = ρ := by
  unfold flushOne at h ⊢
  by_cases hl : ρ.live = true
  · rw [ite_eq_left hl] at h ⊢
    simp only at h ⊢
    generalize (if ρ.ran = true then isDirty H .fixed σ ρ.recs else (true, σ)) = q at h ⊢
    by_cases hq : q.1 = true
    · rw [ite_eq_left hq] at h; cases h
    · rw [ite_eq_right hq]
  · rw [ite_eq_right hl]

/-- A flush leaves a reaction that it does not run as it was (sec-flush). -/
theorem flushAll_none {H : Host T R M A N X} : ∀ (ρs : List (Rx R M A)) (σ : DSt T R M) (k i : Nat) (ρ : Rx R M A),
    ρs[i]? = some ρ → (flushAll H .fixed σ k ρs).2.2[i]? = some none →
    (flushAll H .fixed σ k ρs).2.1[i]? = some ρ
  | [], _, _, _, _, h, _ => by simp at h
  | ρ0 :: ρs, σ, k, 0, ρ, h, h' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, flushAll] at h h' ⊢
    subst h; exact flushOne_none σ k _ h'
  | ρ0 :: ρs, σ, k, i + 1, ρ, h, h' => by
    simp only [List.getElem?_cons_succ, flushAll] at h h' ⊢
    exact flushAll_none ρs _ _ i ρ h h'

theorem stepW_obs {H : Host T R M A N X} (L : HLaws H) {t0 t : T} {rs : List (List (Rd M A) × Bool)}
    {w : W T R M A X} (hw : WInv H t0 w) (h : OInv w t rs) (o : WOp M A N) :
    OInv (stepW H .fixed w o) (dateStep H t o) (readersStep rs o) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases o with
  | set n as =>
    simp only [stepW, setW, dateStep, h1]
    cases H.setter n as t with
    | error x => exact ⟨h1, h2, fun i ρ hi hr => by rw [lastRun_snoc]; exact h3 i ρ hi hr⟩
    | ok p => exact ⟨by simp only [write]; split <;> rfl, h2, fun i ρ hi hr => by rw [lastRun_snoc]; exact h3 i ρ hi hr⟩
  | call rd =>
    obtain ⟨ms, e, _⟩ := doRead_fixed L hw.d ⟨none, none⟩ rd
    simp only [stepW, e]
    exact ⟨(run_reads_time _ ms _).trans h1, h2, fun i ρ hi hr => by rw [lastRun_snoc]; exact h3 i ρ hi hr⟩
  | start k reads =>
    refine ⟨h1, by simp [stepW, readersStep, h2], fun i ρ hi hr => ?_⟩
    simp only [stepW] at hi ⊢
    by_cases hlt : i < w.rxs.length
    · rw [List.getElem?_append_left hlt] at hi; exact h3 i ρ hi hr
    · rw [List.getElem?_append_right (by omega)] at hi
      have := List.mem_of_getElem? hi
      simp only [List.mem_singleton] at this
      subst this; cases hr
  | destroy k =>
    refine ⟨h1, ?_, fun i ρ hi hr => ?_⟩
    · simp only [stepW, readersStep, ← h2]
      apply List.ext_getElem?
      intro j
      simp only [List.getElem?_map, List.getElem?_mapIdx]
      cases w.rxs[j]? with
      | none => rfl
      | some ρ => by_cases e : j = k <;> simp [e]
    · simp only [stepW, List.getElem?_mapIdx] at hi ⊢
      cases hj : w.rxs[i]? with
      | none => simp [hj] at hi
      | some ρ0 =>
        have h0 := h3 i ρ0 hj
        simp only [hj, Option.map_some, Option.some.injEq] at hi
        subst hi
        by_cases e : i = k
        · simp only [e, ite_true] at hr ⊢; rw [← e]; exact h0 hr
        · simp only [e, ite_false] at hr ⊢; exact h0 hr
  | flush =>
    obtain ⟨ms, k1, k2, k3, k4⟩ := flushAll_fixed L w.rxs w.d 0 hw.d hw.rxs
    simp only [stepW, dateStep, readersStep]
    refine ⟨by rw [k1]; exact (run_reads_time _ ms _).trans h1, ?_, fun i ρ' hi hr => ?_⟩
    · rw [← h2]
      apply List.ext_getElem?
      intro j
      simp only [List.getElem?_map]
      cases hj : w.rxs[j]? with
      | none =>
        have : (flushAll H .fixed w.d 0 w.rxs).2.1[j]? = none := by
          rw [List.getElem?_eq_none_iff] at hj ⊢; omega
        rw [this]
      | some ρ =>
        obtain ⟨ρ', out, e1, _, f⟩ := k4 j ρ hj
        rw [e1]; simp [f.reads, f.live]
    · have hlt : i < w.rxs.length := by rw [← k2]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨ρ'', out, e1, e2, f⟩ := k4 i w.rxs[i] (List.getElem?_eq_getElem hlt)
      rw [hi] at e1; cases e1
      rw [lastRun_snoc]
      simp only [lastStep, e2]
      cases out with
      | some vs => simp [f.vals vs rfl]
      | none =>
        -- a reaction that does not run keeps its record
        have hk : (flushAll H .fixed w.d 0 w.rxs).2.1[i]? = some w.rxs[i] :=
          flushAll_none _ _ _ i _ (List.getElem?_eq_getElem hlt) e2
        rw [hi] at hk; cases hk
        exact h3 i _ (List.getElem?_eq_getElem hlt) hr

theorem runW_obs {H : Host T R M A N X} (L : HLaws H) {t0 : T} : ∀ (ops : List (WOp M A N)) {w : W T R M A X}
    {t : T} {rs : List (List (Rd M A) × Bool)}, WInv H t0 w → OInv w t rs →
    OInv (runW H .fixed w ops) (dateAfter H t ops) (ops.foldl readersStep rs)
  | [], _, _, _, _, h => h
  | o :: ops, _, _, _, hw, h => runW_obs L ops (stepW_inv L hw o) (stepW_obs L hw h o)

theorem prog_obs {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) :
    OInv (runW H .fixed (startW σ : W T R M A X) ops) (dateAfter H σ.base.time ops) (readers ops) :=
  runW_obs L ops (prog_inv L hc []) ⟨rfl, rfl, fun _ _ h => by simp [startW] at h⟩

theorem obs_rx {w : W T R M A X} {t : T} {rs : List (List (Rd M A) × Bool)} (h : OInv w t rs) {i : Nat}
    {rds : List (Rd M A)} {b : Bool} (hi : rs[i]? = some (rds, b)) :
    ∃ ρ, w.rxs[i]? = some ρ ∧ ρ.reads = rds ∧ ρ.live = b := by
  rw [← h.rxs, List.getElem?_map] at hi
  cases hj : w.rxs[i]? with
  | none => simp [hj] at hi
  | some ρ =>
    simp only [hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
    exact ⟨ρ, rfl, hi.1, hi.2⟩

/-- **Every reader observes every write, in the observations** (lib.reactivity.date.shared,
    lib.reactivity.date.coercion, sec-sveltedate-reading). For every program over a new date that ends
    with a flush, every reaction that was started and not destroyed has run, and the results of its last
    run are, read by read, those of the same reads (methods with or without arguments, conversions) of a
    plain `Date` on which the same writing methods were called, or IsStrictlyEqual to them. -/
theorem shared_observed {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) (i : Nat) (rds : List (Rd M A))
    (hi : (readers ops)[i]? = some (rds, true)) :
    ∃ vs, lastRun i (runW H .fixed (startW σ : W T R M A X) (ops ++ [.flush])).log = some vs ∧
      vs.length = rds.length ∧
      ∀ (j : Nat) (rd : Rd M A) (v : R), rds[j]? = some rd → vs[j]? = some v → Fresh H (dateAfter H σ.base.time ops) rd v := by
  have ho := prog_obs (X := X) L hc (ops ++ [.flush])
  have hr : readers (ops ++ [.flush]) = readers ops := by simp [readers, readersStep]
  have ht : dateAfter H σ.base.time (ops ++ [.flush]) = dateAfter H σ.base.time ops := by
    simp [dateAfter, dateStep]
  rw [hr, ht] at ho
  obtain ⟨ρ, h1, h2, h3⟩ := obs_rx ho hi
  obtain ⟨k1, k2, k3⟩ := shared_fresh L hc ops ρ (List.mem_of_getElem? h1) h3
  refine ⟨_, ho.last i ρ h1 k1, by rw [← h2, ← k2]; simp, fun j rd v hj hv => ?_⟩
  rw [← h2, ← k2, List.getElem?_map] at hj
  rw [List.getElem?_map] at hv
  cases hq : ρ.recs[j]? with
  | none => simp [hq] at hj
  | some r =>
    simp only [hq, Option.map_some, Option.some.injEq] at hj hv
    subst hj; subst hv
    have := k3 r (List.mem_of_getElem? hq)
    rw [ho.time] at this; exact this

/-- The same for a read outside every reaction, after any program (lib.reactivity.date.shared). -/
theorem call_observed {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) (rd : Rd M A) :
    ∃ v, (runW H .fixed (startW σ) (ops ++ [.call rd])).log =
        (runW H .fixed (startW σ : W T R M A X) ops).log ++ [.call v] ∧
      Fresh H (dateAfter H σ.base.time ops) rd v := by
  obtain ⟨v, h1, h2⟩ := shared_call (X := X) L hc ops rd
  rw [(prog_obs L hc ops).time] at h2; exact ⟨v, h1, h2⟩

/-- **A writing method, in the observations** (lib.reactivity.date.setter-returns). After any program it
    returns what the built-in method returns on a plain `Date` on which the same writing methods were
    called, or throws the same exception. -/
theorem setter_observed {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) (n : N) (as : List A) :
    (runW H .fixed (startW σ) (ops ++ [.set n as])).log =
      (runW H .fixed (startW σ : W T R M A X) ops).log ++
        [match H.setter n as (dateAfter H σ.base.time ops) with
          | .ok (_, r) => .ret r
          | .error x => .throws x] := by
  have h := (prog_obs (X := X) L hc ops).time
  simp only [runW, List.foldl_append, List.foldl_cons, List.foldl_nil, stepW, setW] at h ⊢
  rw [h]
  cases H.setter n as (dateAfter H σ.base.time ops) <;> rfl

/-! ### The calls that an operation makes -/

/-- A read calls the method `m` when the time value is `t`: `m` is the method read, or the built-in
    method read calls `m` (`toJSON`). -/
def Calls (H : Host T R M A N X) (t : T) (rd : Rd M A) (m : M) : Prop :=
  ∃ k, target H rd = some k ∧ (m = k ∨ m ∈ H.inner k t)

theorem called_mem {H : Host T R M A N X} {σ : DSt T R M} {k m : M} (h : m ∈ called H σ k) :
    m = k ∨ m ∈ H.inner k σ.base.time := by
  simp only [called, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · right; unfold innerCalls at h
    split at h
    · exact h
    · split at h
      · cases h
      · exact h
  · exact Or.inl h

/-- The methods that a read evaluates or finds up to date: the one it reads, and otherwise only
    methods that it calls. -/
theorem doRead_calls {H : Host T R M A N X} (L : HLaws H) {t0 : T} {σ : DSt T R M} (h : DInv H t0 σ) (a : Agent)
    (rd : Rd M A) :
    ∃ ms, (doRead H .fixed σ a [] rd).st = adv H σ ms ∧ (∀ m, target H rd = some m → m ∈ ms) ∧
      ∀ m ∈ ms, Calls H σ.base.time rd m := by
  cases rd with
  | meth k =>
    refine ⟨called H σ k, (readM_fixed h a (rd := .meth k) (m := k) rfl).1, ?_, fun m hm => ⟨k, rfl, called_mem hm⟩⟩
    intro m hm; cases hm; simp [called]
  | args k x => exact ⟨[], by simp [doRead, adv_nil], by simp [target], by simp⟩
  | coerce hi =>
    have hv : ∃ t, (refresh H.toOracle σ.base (order H hi).1).2.val = H.res (order H hi).1 t := by
      refine ders_val H.toOracle (σ.past ++ [.read (order H hi).1]) (create t0) (fun _ _ hc => by simp [create] at hc) _ _ ?_
      rw [run_append, ← h.hist]; exact (refresh_cell H.toOracle σ.base _).1
    obtain ⟨t, ht⟩ := hv
    obtain ⟨h1, _, h3, _⟩ := readM_fixed h a (rd := .coerce hi) (m := (order H hi).1) rfl
    have hp : H.isObj (readM H .fixed σ a [] (.coerce hi) (order H hi).1).val = false := by
      rw [h3, ht]; exact first_prim L hi t
    refine ⟨called H σ (order H hi).1, by simp [doRead, hp, h1], ?_, fun m hm => ⟨_, rfl, called_mem hm⟩⟩
    intro m hm; cases hm; simp [called]

theorem callDiffers_append (O : Oracle T R M) (m : M) (x : R) : ∀ (a b : List (Op T M)) (t : T),
    CallDiffers O m x t (a ++ b) ↔ CallDiffers O m x t a ∨ CallDiffers O m x (timeOf t a) b
  | [], b, t => by simp [CallDiffers, timeOf]
  | .write t' :: a, b, t => by simp only [List.cons_append, CallDiffers, timeOf]; exact callDiffers_append O m x a b t'
  | .read k :: a, b, t => by
    simp only [List.cons_append, CallDiffers, timeOf]; rw [callDiffers_append O m x a b t, or_assoc]

theorem callDiffers_reads (O : Oracle T R M) (m : M) (x : R) (t : T) : ∀ ms : List M,
    CallDiffers O m x t (ms.map .read) ↔ m ∈ ms ∧ O.seqR x (O.res m t) = false
  | [] => by simp [CallDiffers]
  | k :: ms => by
    simp only [List.map_cons, CallDiffers, callDiffers_reads O m x t ms, List.mem_cons]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨h1, h⟩)
      · exact ⟨Or.inl rfl, h⟩
      · exact ⟨Or.inr h1, h⟩
    · rintro ⟨rfl | h1, h⟩
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨h1, h⟩

theorem timeOf_reads (ms : List M) (t : T) : timeOf t (ms.map (Op.read (T := T))) = t := by
  induction ms with
  | nil => rfl
  | cons m ms ih => exact ih

/-- In a part of a program: a read outside every reaction for which `C` holds is made while the result
    of `m` differs from `x`. -/
def TailCall (H : Host T R M A N X) (C : T → Rd M A → Prop) (m : M) (x : R) (t : T) (tail : List (WOp M A N)) : Prop :=
  ∃ a rd b, tail = a ++ .call rd :: b ∧ C (dateAfter H t a) rd ∧ H.seqR x (H.res m (dateAfter H t a)) = false

theorem tailCall_cons (H : Host T R M A N X) (C : T → Rd M A → Prop) (m : M) (x : R) (t : T) (o : WOp M A N)
    (os : List (WOp M A N)) :
    TailCall H C m x t (o :: os) ↔
      (∃ rd, o = .call rd ∧ C t rd ∧ H.seqR x (H.res m t) = false) ∨ TailCall H C m x (dateStep H t o) os := by
  constructor
  · rintro ⟨a, rd, b, e, h1, h2⟩
    cases a with
    | nil => simp only [List.nil_append, List.cons.injEq] at e; exact Or.inl ⟨rd, e.1, h1, h2⟩
    | cons o' a =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact Or.inr ⟨a, rd, b, rfl, h1, h2⟩
  · rintro (⟨rd, rfl, h1, h2⟩ | ⟨a, rd, b, rfl, h1, h2⟩)
    · exact ⟨[], rd, os, rfl, h1, h2⟩
    · exact ⟨o :: a, rd, b, rfl, h1, h2⟩

/-- An operation other than a flush, which neither checks nor runs a reaction. -/
def WOp.quiet : WOp M A N → Bool
  | .flush => false
  | _ => true

/-- Between two flushes, the evaluations of a method are made by the reads outside reactions, and a
    reaction that is not destroyed stays as it is. -/
theorem quiet_tail {H : Host T R M A N X} (L : HLaws H) {t0 : T} : ∀ (tail : List (WOp M A N)) {w : W T R M A X}
    {t : T} {rs : List (List (Rd M A) × Bool)}, WInv H t0 w → OInv w t rs → (∀ o ∈ tail, o.quiet = true) →
    (∀ i ρ, w.rxs[i]? = some ρ → .destroy i ∉ tail → (runW H .fixed w tail).rxs[i]? = some ρ) ∧
    ∃ os2, (runW H .fixed w tail).d.past = w.d.past ++ os2 ∧ ∀ m x,
      (TailCall H (fun _ rd => target H rd = some m) m x t tail → CallDiffers H.toOracle m x t os2) ∧
      (CallDiffers H.toOracle m x t os2 → TailCall H (fun u rd => Calls H u rd m) m x t tail)
  | [], w, t, _, _, _, _ => by
    refine ⟨fun i ρ h _ => h, [], by simp [runW], fun m x => ⟨?_, by simp [CallDiffers]⟩⟩
    rintro ⟨a, rd, b, e, _⟩; cases a <;> simp at e
  | o :: tail, w, t, rs, hw, ho, hq => by
    obtain ⟨k1, os2, k2, k3⟩ := quiet_tail L tail (stepW_inv L hw o) (stepW_obs L hw ho o)
      (fun o' h => hq o' (List.mem_cons_of_mem _ h))
    have hrun : runW H .fixed w (o :: tail) = runW H .fixed (stepW H .fixed w o) tail := rfl
    have hqo := hq o List.mem_cons_self
    rw [hrun]
    refine ⟨fun i ρ hi hd => k1 i ρ ?_ (fun h => hd (List.mem_cons_of_mem _ h)), ?_⟩
    · cases o with
      | set n as => simp only [stepW, setW]; cases H.setter n as w.d.base.time <;> exact hi
      | call rd => exact hi
      | start k reads =>
        simp only [stepW]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi
      | destroy j =>
        have : i ≠ j := fun e => hd (by rw [e]; exact List.mem_cons_self)
        simp [stepW, List.getElem?_mapIdx, hi, this]
      | flush => cases hqo
    · cases o with
      | flush => cases hqo
      | start k reads =>
        refine ⟨os2, k2, fun m x => ?_⟩
        rw [tailCall_cons, tailCall_cons]; simpa [dateStep] using k3 m x
      | destroy j =>
        refine ⟨os2, k2, fun m x => ?_⟩
        rw [tailCall_cons, tailCall_cons]; simpa [dateStep] using k3 m x
      | set n as =>
        have ht := ho.time
        simp only [stepW, setW, ht, dateStep] at k2 k3 ⊢
        cases hs : H.setter n as t with
        | error x =>
          simp only [hs] at k2 k3 ⊢
          refine ⟨os2, k2, fun m x => ?_⟩
          rw [tailCall_cons, tailCall_cons]; simpa [dateStep, hs] using k3 m x
        | ok p =>
          simp only [hs] at k2 k3 ⊢
          refine ⟨.write p.1 :: os2, by rw [k2]; simp, fun m x => ?_⟩
          rw [tailCall_cons, tailCall_cons]; simpa [dateStep, hs, CallDiffers] using k3 m x
      | call rd =>
        obtain ⟨ms, e, e1, e2⟩ := doRead_calls L hw.d ⟨none, none⟩ rd
        rw [ho.time] at e2
        refine ⟨ms.map .read ++ os2, by rw [k2]; simp [stepW, e, adv], fun m x => ?_⟩
        rw [tailCall_cons, tailCall_cons, callDiffers_append, callDiffers_reads, timeOf_reads]
        refine ⟨?_, ?_⟩
        · rintro (⟨rd', h, h1, h2⟩ | h)
          · cases h; exact Or.inl ⟨e1 m h1, h2⟩
          · exact Or.inr ((k3 m x).1 h)
        · rintro (⟨h1, h2⟩ | h)
          · exact Or.inl ⟨rd, rfl, e2 m h1, h2⟩
          · exact Or.inr ((k3 m x).2 h)

/-- For a reaction that a flush left clean, `RecChanged` after more writes and calls `os2`, whose net
    effect leaves the result as the reaction saw it, is a call in `os2` made while it differed. -/
theorem recChanged_since {H : Host T R M A N X} (L : HLaws H) {t0 : T} {past os2 : List (Op T M)} {r : Rec R M A} {m : M}
    (h : RecOk H t0 past r) (hm : target H r.rd = some m)
    (hcl : ¬ notified H.toOracle (run H.toOracle (create t0) past) r.dep)
    (hnet : H.seqR r.val (H.res m (timeOf t0 (past ++ os2))) = true) :
    RecChanged H t0 (past ++ os2) r ↔ CallDiffers H.toOracle m r.val (timeOf t0 past) os2 := by
  have htime : ∀ os, timeOf t0 (past.take r.pre ++ os) = timeOf (timeOf t0 (past.take r.pre)) os := by
    intro os
    have e := run_time H.toOracle (create t0 : St T R M) (past.take r.pre ++ os)
    rw [run_append, run_time, run_time] at e
    exact e.symm
  have hxx : H.seqR r.val r.val = true := L.trans _ _ _ hnet (L.symm _ _ hnet)
  have h1 : H.seqR r.val (H.res m (timeOf t0 past)) = true := by
    have := rec_fresh L h hcl
    rw [run_time] at this
    unfold Fresh at this; rw [hostRes_target hm] at this
    rcases this with e | e
    · change r.val = H.res m (timeOf t0 past) at e
      rw [← e]; exact hxx
    · exact e
  have hno : ¬ CallDiffers H.toOracle m r.val (timeOf t0 (past.take r.pre)) (past.drop r.pre) := by
    intro hcd
    refine hcl ((rec_exact L h).mpr ((recChanged_between L h hm h1).mpr ?_))
    obtain ⟨a, b, e, hd⟩ := (callDiffers_iff _ _ _ _ _).mp hcd
    exact ⟨a, b, e, by rw [htime]; exact hd⟩
  have hle := h.1
  rw [recChanged_between L (h.mono os2) hm hnet, List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
  have hiff := callDiffers_iff H.toOracle m r.val (past.drop r.pre ++ os2) (timeOf t0 (past.take r.pre))
  rw [callDiffers_append, ← htime, List.take_append_drop] at hiff
  simp only [htime]
  exact hiff.symm.trans (or_iff_right hno)

/-- **A call between the writes, in the observations** (lib.reactivity.date.getter-read-between). Take
    any program over a new date up to a flush, a reaction that is live then and has only reads without
    arguments, and what it saw in its last run, `vs`. Then any operations other than a flush follow, that
    do not destroy it, and whose writes leave each of its results as it saw it. The next flush
    * runs it again if one of its methods was called in between, outside every reaction, while its
      result differed from what the reaction saw (`dateAfter` gives the time value at that moment), and
    * does not run it otherwise: if it runs it, there was such a call, made directly or by a built-in
      method that was called (`toJSON`).
    Another reaction calls a method in between only during a flush, which checks this reaction too. -/
theorem read_between_observed {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops tail : List (WOp M A N)) (i : Nat) (rds : List (Rd M A))
    (vs : List R) (hi : (readers ops)[i]? = some (rds, true)) (hq : ∀ o ∈ tail, o.quiet = true)
    (hd : .destroy i ∉ tail)
    (hvs : lastRun i (runW H .fixed (startW σ : W T R M A X) (ops ++ [.flush])).log = some vs)
    (hnet : ∀ (j : Nat) (rd : Rd M A) (v : R), rds[j]? = some rd → vs[j]? = some v → ∃ m, target H rd = some m ∧
      H.seqR v (H.res m (dateAfter H σ.base.time (ops ++ tail))) = true) :
    ∃ runs, (runW H .fixed (startW σ) (ops ++ [.flush] ++ tail ++ [.flush])).log =
        (runW H .fixed (startW σ : W T R M A X) (ops ++ [.flush] ++ tail)).log ++ [.flush runs] ∧
      ((∃ (j : Nat) (rd : Rd M A) (v : R) (m : M), rds[j]? = some rd ∧ vs[j]? = some v ∧ target H rd = some m ∧
          TailCall H (fun _ rd' => target H rd' = some m) m v (dateAfter H σ.base.time ops) tail) →
        ∃ vs', runs[i]? = some (some vs')) ∧
      ((∃ vs', runs[i]? = some (some vs')) →
        ∃ (j : Nat) (rd : Rd M A) (v : R) (m : M), rds[j]? = some rd ∧ vs[j]? = some v ∧ target H rd = some m ∧
          TailCall H (fun u rd' => Calls H u rd' m) m v (dateAfter H σ.base.time ops) tail) := by
  have hw := prog_inv (X := X) L hc (ops ++ [.flush])
  have ho := prog_obs (X := X) L hc (ops ++ [.flush])
  have ht : dateAfter H σ.base.time (ops ++ [.flush]) = dateAfter H σ.base.time ops := by
    simp [dateAfter, dateStep]
  have hrs : readers (ops ++ [.flush]) = readers ops := by simp [readers, readersStep]
  rw [ht, hrs] at ho
  obtain ⟨ρ, h1, h2, h3⟩ := obs_rx ho hi
  obtain ⟨hran, hrds, _⟩ := shared_fresh L hc ops ρ (List.mem_of_getElem? h1) h3
  have hval := ho.last i ρ h1 hran
  rw [hvs, Option.some.injEq] at hval
  -- the flush left the reaction clean
  have hclean : ∀ r ∈ ρ.recs, ¬ notified H.toOracle (runW H .fixed (startW σ : W T R M A X) (ops ++ [.flush])).d.base r.dep := by
    have hw0 : WInv H σ.base.time (runW H .fixed (startW σ : W T R M A X) ops) := prog_inv L hc ops
    have e : runW H .fixed (startW σ : W T R M A X) (ops ++ [.flush]) = stepW H .fixed (runW H .fixed (startW σ) ops) .flush := by
      simp [runW, List.foldl_append]
    obtain ⟨ms, e1, e2⟩ := flushAll_mem L hw0
    have hρ := List.mem_of_getElem? h1
    rw [e] at hρ ⊢
    obtain ⟨ρ0, out, _, f⟩ := e2 ρ hρ
    intro r hr hn
    refine (f.clean (f.live ▸ h3)).2 r hr ((notified_reads H.toOracle ms _ r.dep).mp ?_)
    simp only [stepW, e1] at hn; exact hn
  obtain ⟨q1, os2, q2, q3⟩ := quiet_tail L tail hw ho hq
  have happ : runW H .fixed (startW σ : W T R M A X) (ops ++ [.flush] ++ tail) =
      runW H .fixed (runW H .fixed (startW σ) (ops ++ [.flush])) tail := by simp [runW, List.foldl_append]
  have hi2 := q1 i ρ h1 hd
  rw [← happ] at hi2 q2
  obtain ⟨_, runs, r1, r2⟩ := rerun_exact L hc (ops ++ [.flush] ++ tail) i ρ hi2 h3 hran
  refine ⟨runs, r1, ?_⟩
  -- the time value before and after the tail
  have ht1 : timeOf σ.base.time (runW H .fixed (startW σ : W T R M A X) (ops ++ [.flush])).d.past = dateAfter H σ.base.time ops := by
    have := ho.time; rw [hw.d.hist, run_time] at this; exact this
  have hw2 := prog_inv (X := X) L hc (ops ++ [.flush] ++ tail)
  have ht2 : timeOf σ.base.time (runW H .fixed (startW σ : W T R M A X) (ops ++ [.flush] ++ tail)).d.past =
      dateAfter H σ.base.time (ops ++ tail) := by
    have := (prog_obs (X := X) L hc (ops ++ [.flush] ++ tail)).time
    rw [hw2.d.hist, run_time] at this
    refine this.trans ?_
    simp [dateAfter, dateStep]
  have hok := (hw.rxs ρ (List.mem_of_getElem? h1) hran).2
  -- each record, by its index
  have key : ∀ (j : Nat) (r : Rec R M A), ρ.recs[j]? = some r → rds[j]? = some r.rd ∧ vs[j]? = some r.val ∧
      ∃ m, target H r.rd = some m ∧
        (RecChanged H σ.base.time (runW H .fixed (startW σ : W T R M A X) (ops ++ [.flush] ++ tail)).d.past r ↔
          CallDiffers H.toOracle m r.val (dateAfter H σ.base.time ops) os2) := by
    intro j r hj
    have a1 : rds[j]? = some r.rd := by rw [← h2, ← hrds, List.getElem?_map, hj]; rfl
    have a2 : vs[j]? = some r.val := by rw [hval, List.getElem?_map, hj]; rfl
    obtain ⟨m, hm, hn⟩ := hnet j _ _ a1 a2
    refine ⟨a1, a2, m, hm, ?_⟩
    have hr := List.mem_of_getElem? hj
    have hcl := hclean r hr
    rw [hw.d.hist] at hcl
    rw [← ht2, q2] at hn
    rw [q2, ← ht1]
    exact recChanged_since L (hok r hr) hm hcl hn
  constructor
  · rintro ⟨j, rd, v, m, a1, a2, hm, htc⟩
    rw [hval, List.getElem?_map] at a2
    cases hj : ρ.recs[j]? with
    | none => simp [hj] at a2
    | some r =>
      obtain ⟨b1, _, m', hm', hiff⟩ := key j r hj
      simp only [hj, Option.map_some, Option.some.injEq] at a2
      rw [a1, Option.some.injEq] at b1
      subst a2; subst b1
      rw [hm, Option.some.injEq] at hm'; subst hm'
      exact r2.mpr ⟨r, List.mem_of_getElem? hj, hiff.mpr ((q3 m r.val).1 htc)⟩
  · intro hrun
    obtain ⟨r, hr, hch⟩ := r2.mp hrun
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    obtain ⟨b1, b2, m, hm, hiff⟩ := key j r hj
    exact ⟨j, r.rd, r.val, m, b1, b2, hm, (q3 m r.val).2 (hiff.mp hch)⟩

end Pkg20StdlibReactivity05
end SvelteStdlib
