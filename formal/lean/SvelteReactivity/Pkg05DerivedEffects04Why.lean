/-
  Annex D.1, package 05-derived-effects-04: why effects are created and destroyed. The theorems of the other files
  end with "unless DestroyEffect is performed on the effect", and those about ValidateEffectCreation are about one call of
  `$effect`. This file proves, for every operation and every history, whatever the functions of the program do:
  * an effect is destroyed only because the function that `$effect.root` returned for it is called, its creation throws,
    the derived that created it is evaluated again, or its parent runs again, is suspended or is destroyed (`Blame`);
  * an effect other than a root is never created while a teardown function that RunTeardown calls is running, however
    deep in the calls;
  * the parent of an effect that a derived creates is the owner of the derived, so a derived without an owner never
    creates one.

  Clause references: those of `Pkg05DerivedEffects04Machine.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04Flush

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {lv : Nat}

/-! ### Definitions -/

/-- **Why effect `e` was destroyed between `a` and `b`**: the program stopped it, its creation threw, the derived that
  created it is being evaluated again, or its parent is being destroyed, runs again or is suspended (its teardown
  function is called). -/
def Blame (a b : St V) (e : Nat) : Prop :=
  New a b (.stop e) ∨ New a b (.failed e) ∨ ∃ k m p, Ev.made e k m p ∈ b.log ∧ k ≠ .root ∧
    ((∃ d, m = some d ∧ New a b (.renew d)) ∨
      ∃ q, p = some q ∧ (New a b (.destroying q) ∨ New a b (.rerun q) ∨ New a b (.td q)))

theorem Blame.left {a b c : St V} {e : Nat} (h : Blame a b e) (m : Mono b c) : Blame a c e := by
  rcases h with h | h | ⟨k, m', p, h1, h2, h3⟩
  · exact .inl (h.left m)
  · exact .inr (.inl (h.left m))
  · refine .inr (.inr ⟨k, m', p, m.mem h1, h2, ?_⟩)
    rcases h3 with ⟨d, h3, h4⟩ | ⟨q, h3, h4⟩
    · exact .inl ⟨d, h3, h4.left m⟩
    · exact .inr ⟨q, h3, h4.imp (·.left m) (·.imp (·.left m) (·.left m))⟩

theorem Blame.right {a b c : St V} {e : Nat} (m : Mono a b) (h : Blame b c e) : Blame a c e := by
  rcases h with h | h | ⟨k, m', p, h1, h2, h3⟩
  · exact .inl (h.right m)
  · exact .inr (.inl (h.right m))
  · refine .inr (.inr ⟨k, m', p, h1, h2, ?_⟩)
    rcases h3 with ⟨d, h3, h4⟩ | ⟨q, h3, h4⟩
    · exact .inl ⟨d, h3, h4.right m⟩
    · exact .inr ⟨q, h3, h4.imp (·.right m) (·.imp (·.right m) (·.right m))⟩

/-- The log has the creation of every effect, with its kind and the derived that created it, and of every child with
  its parent. -/
structure Known (st : St V) : Prop where
  kids : ∀ p k, k ∈ (st.effs p).kids → ∃ kd m, Ev.made k kd m (some p) ∈ st.log
  made : ∀ e, e < st.ne → ∃ p, Ev.made e (st.effs e).kind (st.effs e).maker p ∈ st.log

/-- What the agent state of a function says about the running derived: the current effect is its owner. -/
def CtxOk (c : Ctx) (st : St V) : Prop := ∀ d, c.ar = some (.der d) → d < st.nd ∧ c.ae = (st.ders d).owner

/-- What the callers of an operation provide besides `Pre`. -/
def PreC : Task V → St V → Prop
  | .exec c _, st | .mk c _ _, st => CtxOk c st
  | .destroyL _ es, st => ∀ x, x ∈ es → x < st.ne
  | _, _ => True

/-- InTeardown when an operation starts. -/
def tdOf : Task V → Bool
  | .exec c _ | .get c _ _ | .update c _ | .check c _ | .evalD c _ | .destroyOwned c _ | .runE c _ _ | .mk c _ _
  | .destroy c _ | .destroyL c _ | .tear c _ _ | .drop c _ _ | .suspend c _ | .resume c _ | .reconn c _
  | .relink c _ _ => c.td
  | .trav _ | .users _ | .round | .flush => false

/-- The effects that an operation is asked to destroy. -/
def Tg : Task V → St V → Nat → Prop
  | .destroy _ e, _, x => x = e
  | .destroyL _ es, st, x => x ∈ es ∧ x < st.ne ∧ (st.effs x).kind ≠ .root
  | .destroyOwned _ d, st, x => ∃ k p, Ev.made x k (some d) p ∈ st.log ∧ k ≠ .root
  | _, _, _ => False

/-- A condition on an effect that lasts. -/
def Lasts (cf : Cfg V) (T : St V → Nat → Prop) : Prop := ∀ a b, Steps cf 3 a b → ∀ e, T a e → T b e

theorem lasts_tg (t : Task V) : Lasts cf (Tg t) := by
  intro a b h e hT
  have M := h.monoS
  cases t <;> try exact hT
  · obtain ⟨k, p, h1, h2⟩ := hT; exact ⟨k, p, M.mem h1, h2⟩
  · exact ⟨hT.1, Nat.lt_of_lt_of_le hT.2.1 M.ne, by rw [M.kind e hT.2.1]; exact hT.2.2⟩

/-- What this file proves about an operation from `a` to `b`. -/
structure Y (cf : Cfg V) (td : Bool) (T : St V → Nat → Prop) (a b : St V) : Prop where
  steps : Steps cf 3 a b
  kids : Known a → Known b
  made : ∀ e k m p, New a b (.made e k m p) → k ≠ .root →
    td = false ∧ p.isSome = true ∧ ∀ d, m = some d → d < b.nd ∧ p = (b.ders d).owner
  dest : ∀ e, New a b (.destroying e) → T b e ∨ Blame a b e

/-- No effect in particular. -/
def No : St V → Nat → Prop := fun _ _ => False

/-- The contract of the operations. -/
def Fine (cf : Cfg V) (rec : Task V → St V → Res V) : Prop :=
  ∀ t st, InvE st → Pre t st → Known st → PreC t st → Y cf (tdOf t) (Tg t) st (rec t st).1

/-! ### The owner of a derived -/

theorem mic_owner {a b : St V} (m : Mic cf lv a b) (d : Nat) (hd : d < a.nd) : (b.ders d).owner = (a.ders d).owner := by
  have X : ∀ (x : Nat) (r : DR V), b.ders = fset a.ders x r → (d = x → r.owner = (a.ders x).owner) →
      (b.ders d).owner = (a.ders d).owner := by
    intro x r hb h
    by_cases hx : d = x
    · subst hx; rw [hb, fset_same]; exact h rfl
    · rw [hb, fset_ne _ _ hx]
  have S : b.ders = a.ders → (b.ders d).owner = (a.ders d).owner := fun h => by rw [h]
  cases m with
  | newSrc tr v => exact S (by unfold newSrc ownS; split <;> rfl)
  | newDer tr fn ae =>
    exact X a.nd { fn := fn, owner := ae } (by unfold newDer ownS; split <;> rfl) (fun h => by omega)
  | newEff kind fn c hv =>
    show ((match makerOf c a with
      | some d => if kind = EKind.root then a.ders else fset a.ders d { a.ders d with owned := (a.ders d).owned ++ [a.ne] }
      | none => a.ders) d).owner = _
    cases makerOf c a with
    | none => rfl
    | some x =>
      dsimp only
      by_cases hk : kind = .root
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk]
        by_cases hx : d = x
        · subst hx; rw [fset_same]
        · rw [fset_ne _ _ hx]
  | attach p e _ => exact S (by unfold attach; split <;> rfl)
  | track s => exact S (by unfold track; split <;> rfl)
  | commitE e F rest hr hx hc => exact S (by unfold commitE; split <;> rfl)
  | commitD x F rest hr hx => exact X x _ rfl (fun _ => rfl)
  | setVal x r hx => unfold setVal; split
                     · rfl
                     · by_cases h : d = x
                       · subst h; simp [St.setD]
                       · simp [St.setD, fset_ne _ _ h]
  | addReact rx s => unfold addReact; repeat' split
                     · rfl
                     · rfl
                     · rename_i k _
                       by_cases h : d = k
                       · subst h; simp [St.setD]
                       · simp [St.setD, fset_ne _ _ h]
  | delReact rx k => exact X k _ rfl (fun _ => rfl)
  | disconnect k => exact X k _ rfl (fun _ => rfl)
  | connect k => exact X k _ rfl (fun _ => rfl)
  | markDead e ht hy hr => exact S (by unfold markDead; split <;> rfl)
  | popOwned x e h => exact X x _ rfl (fun _ => rfl)
  | _ => exact S rfl

theorem steps_owner {a b : St V} (h : Steps cf lv a b) (d : Nat) (hd : d < a.nd) : (b.ders d).owner = (a.ders d).owner := by
  induction h with
  | refl => rfl
  | snoc h m ih => rw [mic_owner m d (Nat.lt_of_lt_of_le hd h.monoS.nd), ih]

theorem CtxOk.steps {c : Ctx} {a b : St V} (h : CtxOk c a) (k : Steps cf lv a b) : CtxOk c b := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  exact ⟨Nat.lt_of_lt_of_le h1 k.monoS.nd, by rw [steps_owner k d h1]; exact h2⟩

/-! ### Sequences -/

theorem Y.inv {td : Bool} {T : St V → Nat → Prop} {a b : St V} (h : Y cf td T a b) (hi : InvE a) : InvE b := h.steps.inv hi

theorem Y.refl {td : Bool} {T : St V → Nat → Prop} (a : St V) : Y cf td T a a :=
  ⟨.refl, id, fun _ _ _ _ h => absurd h New.irrefl, fun _ h => absurd h New.irrefl⟩

/-- One operation after another; what the two were asked to destroy has a reason, or is what the whole is asked to
  destroy. -/
theorem Y.join {td : Bool} {T T1 T2 : St V → Nat → Prop} {a b c : St V} (h1 : Y cf td T1 a b) (h2 : Y cf td T2 b c)
    (t1 : ∀ e, T1 b e → T c e ∨ Blame a c e) (t2 : ∀ e, T2 c e → T c e ∨ Blame a c e) : Y cf td T a c := by
  have M1 := h1.steps.monoS
  have M2 := h2.steps.monoS
  refine ⟨h1.steps.trans h2.steps, fun h => h2.kids (h1.kids h), fun e k m p h hk => ?_, fun e h => ?_⟩
  · rcases New.split M1 M2 h with h | h
    · obtain ⟨a1, a2, a3⟩ := h1.made e k m p h hk
      refine ⟨a1, a2, fun d hd => ?_⟩
      obtain ⟨b1, b2⟩ := a3 d hd
      exact ⟨Nat.lt_of_lt_of_le b1 M2.nd, by rw [steps_owner h2.steps d b1]; exact b2⟩
    · exact h2.made e k m p h hk
  · rcases New.split M1 M2 h with h | h
    · exact (h1.dest e h).elim (t1 e) (fun h => .inr (h.left M2))
    · exact (h2.dest e h).elim (t2 e) (fun h => .inr (Blame.right M1 h))

theorem Y.trans {td : Bool} {T : St V → Nat → Prop} (hT : Lasts cf T) {a b c : St V} (h1 : Y cf td T a b) (h2 : Y cf td T b c) :
    Y cf td T a c := h1.join h2 (fun e h => .inl (hT b c h2.steps e h)) (fun _ => .inl)

theorem lasts_no : Lasts cf (No (V := V)) := fun _ _ _ _ h => h

/-- An operation that is asked to destroy nothing. -/
theorem Y.weak {td : Bool} {T : St V → Nat → Prop} {a b : St V} (h : Y cf td No a b) : Y cf td T a b :=
  ⟨h.steps, h.kids, h.made, fun e he => (h.dest e he).elim False.elim .inr⟩

/-- While a teardown function that RunTeardown calls is running, only roots are created, so the operation may stand in
  one that starts without InTeardown. -/
theorem Y.inTd {td : Bool} {T : St V → Nat → Prop} {a b : St V} (h : Y cf true T a b) : Y cf td T a b :=
  ⟨h.steps, h.kids, fun e k m p he hk => (by have := (h.made e k m p he hk).1; cases this), h.dest⟩

theorem andThen_Y {td : Bool} {T : St V → Nat → Prop} (hT : Lasts cf T) {st : St V} {r : Res V} {f : Out V → St V → Res V}
    (h : Y cf td T st r.1) (hf : ∀ o st1, r = (st1, .ok o) → Y cf td T st1 (f o st1).1) : Y cf td T st (andThen r f).1 := by
  obtain ⟨st1, x | o⟩ := r
  · exact h
  · exact h.trans hT (hf o st1 rfl)

/-- The same, for a caller that keeps what happened since `st`. -/
theorem andThen_acc {td : Bool} {T : St V → Nat → Prop} {st : St V} {r : Res V} {f : Out V → St V → Res V}
    (h : Y cf td T st r.1) (hf : ∀ o st1, r = (st1, .ok o) → Y cf td T st (f o st1).1) : Y cf td T st (andThen r f).1 := by
  obtain ⟨st1, x | o⟩ := r
  · exact h
  · exact hf o st1 rfl

/-! ### The primitive changes -/

/-- The events that this file is about. -/
def loud : Ev V → Bool
  | .made _ _ _ _ | .destroying _ => true
  | _ => false

/-- A primitive change that creates nothing, destroys nothing and gives no effect a child. -/
structure Calm (a b : St V) : Prop where
  log : ∀ x, New a b x → loud x = false
  kids : ∀ p k, k ∈ (b.effs p).kids → k ∈ (a.effs p).kids

theorem madeLog_mic {a b : St V} (m : Mic cf lv a b) (hn : b.ne = a.ne)
    (h : ∀ e, e < a.ne → ∃ p, Ev.made e (a.effs e).kind (a.effs e).maker p ∈ a.log) :
    ∀ e, e < b.ne → ∃ p, Ev.made e (b.effs e).kind (b.effs e).maker p ∈ b.log := by
  intro e he
  rw [hn] at he
  have M := mic_monoS m
  obtain ⟨p, hp⟩ := h e he
  exact ⟨p, by rw [M.kind e he, M.maker e he]; exact M.mem hp⟩

theorem Y.prim {td : Bool} {T : St V → Nat → Prop} {a b : St V} (m : Mic cf lv a b) (hl : lv ≤ 3) (hn : b.ne = a.ne)
    (h : Calm a b) : Y cf td T a b := by
  refine ⟨(m.mono hl).one, fun K => ⟨fun p k hk => ?_, madeLog_mic m hn K.made⟩, fun e k m p he _ => ?_, fun e he => ?_⟩
  · obtain ⟨kd, m', h'⟩ := K.kids p k (h.kids p k hk); exact ⟨kd, m', (mic_monoS m).mem h'⟩
  · have := h.log _ he; cases this
  · have := h.log _ he; cases this

theorem log_same {a b : St V} (h : b.log = a.log) : ∀ x, New a b x → loud x = false := by
  rintro x ⟨l, hl, hx⟩
  rw [h] at hl; have : l = [] := by simpa using hl.symm
  subst this; cases hx

theorem log_one {a b : St V} {y : Ev V} (h : b.log = a.log ++ [y]) (hy : loud y = false) : ∀ x, New a b x → loud x = false := by
  rintro x ⟨l, hl, hx⟩
  rw [h] at hl; have : l = [y] := (List.append_cancel_left hl).symm
  subst this; rw [List.mem_singleton.mp hx]; exact hy

theorem kids_same {a b : St V} (h : b.effs = a.effs) : ∀ p k, k ∈ (b.effs p).kids → k ∈ (a.effs p).kids := by
  intro p k hk; rwa [h] at hk

theorem kids_set {a b : St V} {x : Nat} {r : ER V} (h : b.effs = fset a.effs x r) (hr : ∀ k, k ∈ r.kids → k ∈ (a.effs x).kids) :
    ∀ p k, k ∈ (b.effs p).kids → k ∈ (a.effs p).kids := by
  intro p k hk; rw [h] at hk
  by_cases hp : p = x
  · subst hp; rw [fset_same] at hk; exact hr k hk
  · rwa [fset_ne _ _ hp] at hk

theorem calm_ownS (tr : Bool) (s : Sig) (st : St V) : Calm st (ownS tr s st) := by
  unfold ownS; split
  · exact ⟨log_one rfl rfl, kids_same rfl⟩
  · exact ⟨log_same rfl, kids_same rfl⟩

/-- Every primitive change is calm, but for the creation of an effect, the event of DestroyEffect, and the addition of a
  child. -/
theorem mic_calm {a b : St V} (m : Mic cf lv a b) : (b.ne = a.ne ∧ Calm a b) ∨ (∃ e, b = a.emit (.destroying e)) ∨
    (∃ k f c, b = newEff k f c a) ∨ ∃ p e, b = attach p e a := by
  have one : ∀ {y : Ev V}, b.log = a.log ++ [y] → loud y = false → b.effs = a.effs → b.ne = a.ne → b.ne = a.ne ∧ Calm a b :=
    fun h1 h2 h3 h4 => ⟨h4, log_one h1 h2, kids_same h3⟩
  have non : b.log = a.log → b.effs = a.effs → b.ne = a.ne → b.ne = a.ne ∧ Calm a b :=
    fun h1 h3 h4 => ⟨h4, log_same h1, kids_same h3⟩
  cases m with
  | note e h =>
    cases e <;> first
      | exact .inl (one rfl rfl rfl rfl)
      | exact .inr (.inl ⟨_, rfl⟩)
      | cases h
  | newSrc tr v =>
    have h := calm_ownS tr (.src a.ns) { a with sval := fset a.sval a.ns v, ns := a.ns + 1 }
    exact .inl ⟨(ownS_effs _ _ _).2, h.log, h.kids⟩
  | newDer tr fn ae =>
    have h := calm_ownS tr (.der a.nd) { a with ders := fset a.ders a.nd { fn := fn, owner := ae }, nd := a.nd + 1 }
    exact .inl ⟨(ownS_effs _ _ _).2, h.log, h.kids⟩
  | newEff kind fn c hv => exact .inr (.inr (.inl ⟨kind, fn, c, rfl⟩))
  | attach p e _ => exact .inr (.inr (.inr ⟨p, e, rfl⟩))
  | track s =>
    refine .inl ?_
    unfold track; split
    · exact ⟨rfl, log_same rfl, kids_same rfl⟩
    · exact ⟨rfl, log_one rfl rfl, kids_same rfl⟩
  | setSrc i v => exact .inl (one rfl rfl rfl rfl)
  | beginD d ho => exact .inl (one rfl rfl rfl rfl)
  | beginE e hm hd ht => exact .inl ⟨rfl, log_one rfl rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  | commitE e F rest hr hx hc =>
    refine .inl ?_
    unfold commitE; split
    · exact ⟨rfl, log_same rfl, kids_same rfl⟩
    · exact ⟨rfl, log_same rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  | setVal d r hd =>
    refine .inl ?_
    unfold setVal; split <;> exact ⟨rfl, log_same rfl, kids_same rfl⟩
  | addReact rx s =>
    refine .inl ?_
    unfold addReact; repeat' split
    all_goals exact ⟨rfl, log_same rfl, kids_same rfl⟩
  | disconnect k => exact .inl (one rfl rfl rfl rfl)
  | connect d => exact .inl (one rfl rfl rfl rfl)
  | beginRec d => exact .inl (one rfl rfl rfl rfl)
  | takeTd e hl ht => exact .inl ⟨rfl, log_one rfl rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  | takeTdDead e ht hy => exact .inl ⟨rfl, log_one rfl rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  | setTd e F rest p hr hx hd => exact .inl ⟨rfl, log_one rfl rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  | endDead e F rest hr hx hd =>
    refine .inl ⟨rfl, ?_, kids_same rfl⟩
    rintro x ⟨l, hl, hx⟩
    have h : l = [.ended e F.id true] ++ [.td e] := (List.append_cancel_left (hl.symm.trans (List.append_assoc _ _ _)))
    subst h
    rcases List.mem_append.mp hx with hx | hx <;> rw [List.mem_singleton.mp hx] <;> rfl
  | suspE e ht => exact .inl ⟨rfl, log_one rfl rfl, kids_set (x := e) rfl (fun _ h => by cases h)⟩
  | clearKids e => exact .inl ⟨rfl, log_same rfl, kids_set (x := e) rfl (fun _ h => by cases h)⟩
  | detach e => exact .inl ⟨rfl, log_same rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  | clearDeps e hy => exact .inl ⟨rfl, log_same rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  | markDead e ht hy hr =>
    refine .inl ?_
    unfold markDead; split
    · exact ⟨rfl, log_same rfl, kids_same rfl⟩
    · exact ⟨rfl, log_one rfl rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  | _ => exact .inl (non rfl rfl rfl)

/-- The event of DestroyEffect. -/
theorem Y.destroying {td : Bool} {T : St V → Nat → Prop} (st : St V) {e : Nat} (h : T (st.emit (.destroying e)) e) :
    Y cf td T st (st.emit (.destroying e)) := by
  have m : Mic cf 3 st (st.emit (.destroying e)) := .note _ rfl
  refine ⟨m.one, fun K => ⟨fun p k hk => ?_, madeLog_mic m rfl K.made⟩, ?_, ?_⟩
  · obtain ⟨kd, m', h'⟩ := K.kids p k hk; exact ⟨kd, m', (mic_monoS m).mem h'⟩
  · rintro x k m p ⟨l, hl, hx⟩ _
    have : l = [.destroying e] := (List.append_cancel_left hl).symm
    subst this; cases List.mem_singleton.mp hx
  · rintro x ⟨l, hl, hx⟩
    have : l = [.destroying e] := (List.append_cancel_left hl).symm
    subst this; cases List.mem_singleton.mp hx; exact .inl h

/-- The creation of an effect: ValidateEffectCreation accepted it, and the owner of the derived that creates it is the
  current effect. -/
theorem Y.create {T : St V → Nat → Prop} (st : St V) {kind : EKind} {fn : Prog V} {c : Ctx} (hv : validate (V := V) c kind = none)
    (hc : CtxOk c st) : Y cf c.td T st (newEff kind fn c st) := by
  have m : Mic cf 3 st (newEff kind fn c st) := .newEff kind fn c hv
  have M := mic_monoS m
  have E : (newEff kind fn c st).effs st.ne = { kind := kind, fn := fn, parent := c.ae, maker := makerOf c st, pending := true } := by
    simp [newEff, St.emit]
  have hlog : (newEff kind fn c st).log = st.log ++ [.made st.ne kind (makerOf c st) c.ae] := rfl
  refine ⟨m.one, fun K => ⟨fun p k hk => ?_, fun e he => ?_⟩, ?_, ?_⟩
  · by_cases hp : p = st.ne
    · subst hp; rw [E] at hk; cases hk
    · rw [show (newEff kind fn c st).effs p = st.effs p from fset_ne _ _ hp] at hk
      obtain ⟨kd, m', h'⟩ := K.kids p k hk; exact ⟨kd, m', M.mem h'⟩
  · by_cases hp : e = st.ne
    · subst hp; rw [E]; exact ⟨c.ae, by rw [hlog]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    · have he' : e < st.ne := by have : (newEff kind fn c st).ne = st.ne + 1 := rfl
                                 omega
      obtain ⟨p, h⟩ := K.made e he'
      exact ⟨p, by rw [M.kind e he', M.maker e he']; exact M.mem h⟩
  · rintro e k m' p ⟨l, hl, hx⟩ hk
    have : l = [.made st.ne kind (makerOf c st) c.ae] := (List.append_cancel_left (hlog.symm.trans hl)).symm
    subst this; cases List.mem_singleton.mp hx
    rw [validate_eq _ hk] at hv
    cases hae : c.ae with
    | none => rw [hae] at hv; simp at hv; split at hv <;> cases hv
    | some a =>
      rw [hae] at hv
      refine ⟨by cases h : c.td <;> simp_all, rfl, fun d hd => ?_⟩
      have hr : c.ar = some (.der d) := by
        unfold makerOf at hd
        split at hd
        · rename_i x h; split at hd
          · cases hd; exact h
          · cases hd
        · cases hd
      obtain ⟨h1, h2⟩ := hc d hr
      exact ⟨h1, by rw [mic_owner m d h1, ← h2, hae]⟩
  · rintro e ⟨l, hl, hx⟩
    have : l = [.made st.ne kind (makerOf c st) c.ae] := (List.append_cancel_left (hlog.symm.trans hl)).symm
    subst this; cases List.mem_singleton.mp hx

/-- The new effect becomes a child of the effect that the log has as its parent. -/
theorem Y.attach {td : Bool} {T : St V → Nat → Prop} (st : St V) {p : Option Nat} {e : Nat} (he : e < st.ne) {k : EKind} {m : Option Nat}
    (h : Ev.made e k m p ∈ st.log) : Y cf td T st (attach p e st) := by
  have mi : Mic cf 3 st (Pkg05DerivedEffects04.attach p e st) := .attach p e he
  have hlog : (Pkg05DerivedEffects04.attach p e st).log = st.log := by
    unfold Pkg05DerivedEffects04.attach; split <;> rfl
  have hne : (Pkg05DerivedEffects04.attach p e st).ne = st.ne := by
    unfold Pkg05DerivedEffects04.attach; split <;> rfl
  refine ⟨mi.one, fun K => ⟨fun q x hx => ?_, madeLog_mic mi hne K.made⟩, fun e k m p he _ => ?_, fun e he => ?_⟩
  · rw [hlog]
    cases p with
    | none => exact K.kids q x hx
    | some p =>
      by_cases hq : q = p
      · subst hq
        rw [show (Pkg05DerivedEffects04.attach (some q) e st).effs q = { st.effs q with kids := (st.effs q).kids ++ [e] } from fset_same _ _ _] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact K.kids q x hx
        · rw [List.mem_singleton.mp hx]; exact ⟨k, m, h⟩
      · rw [show (Pkg05DerivedEffects04.attach (some p) e st).effs q = st.effs q from fset_ne _ _ hq] at hx
        exact K.kids q x hx
  · have := log_same hlog _ he; cases this
  · have := log_same hlog _ he; cases this

/-! ### The operations -/

/-- A calm primitive change, with its level. -/
theorem Y.calm {td : Bool} {T : St V → Nat → Prop} {a b : St V} (m : Mic cf lv a b) (hl : lv ≤ 3) (hn : b.ne = a.ne ∧ Calm a b) :
    Y cf td T a b := .prim m hl hn.1 hn.2

theorem Y.note {td : Bool} {T : St V → Nat → Prop} (st : St V) {e : Ev V} (h : plain e = true) (h' : loud e = false) :
    Y cf td T st (st.emit e) := .prim (lv := 0) (.note e h) (Nat.zero_le _) rfl ⟨log_one rfl h', kids_same rfl⟩

theorem Y.addReacts {td : Bool} {T : St V → Nat → Prop} (hT : Lasts cf T) (rx : Rx) (ss : List Sig) : ∀ st : St V,
    Y cf td T st (addReacts rx ss st) := by
  induction ss with
  | nil => intro st; exact .refl st
  | cons s ss ih =>
    intro st
    refine Y.trans hT (b := addReact rx s st) (.prim (lv := 0) (.addReact rx s) (Nat.zero_le _) ?_ ⟨log_same ?_, kids_same ?_⟩) (ih _)
    all_goals (unfold addReact; repeat' split) <;> rfl

theorem Y.setVal {td : Bool} {T : St V → Nat → Prop} {d : Nat} {st : St V} (h : d < st.nd) (r : Except (Err V) V) :
    Y cf td T st (setVal cf d r st) := by
  refine .prim (lv := 0) (.setVal d r h) (Nat.zero_le _) ?_ ⟨log_same ?_, kids_same ?_⟩
  all_goals unfold Pkg05DerivedEffects04.setVal; split <;> rfl

theorem Y.popRun {td : Bool} {T : St V → Nat → Prop} (st : St V) : Y cf td T st (popRun st) :=
  .prim (lv := 0) .popRun (Nat.zero_le _) rfl ⟨log_same rfl, kids_same rfl⟩

theorem Y.markDead {td : Bool} {T : St V → Nat → Prop} {e : Nat} {st : St V} (m : Mic cf 0 st (markDead e st)) :
    Y cf td T st (markDead e st) := by
  rcases mic_calm m with h | ⟨x, h⟩ | ⟨k, f, c, h⟩ | ⟨p, x, h⟩
  · exact .calm m (Nat.zero_le _) h
  all_goals
    unfold Pkg05DerivedEffects04.markDead at h m ⊢
    split at h
  · rename_i hd; rw [ite_eq_left hd]; exact .refl st
  · have := congrArg St.log h; simp [St.emit, St.setE] at this
  · rename_i hd; rw [ite_eq_left hd]; exact .refl st
  · have := congrArg St.log h; simp [St.emit, St.setE, newEff] at this
  · rename_i hd; rw [ite_eq_left hd]; exact .refl st
  · have := congrArg St.log h
    unfold Pkg05DerivedEffects04.attach at this; split at this <;> simp [St.emit, St.setE] at this

theorem lvl_le (t : Task V) : lvl t ≤ 3 := by
  cases t <;> simp [lvl] <;> split <;> omega

/-- The children of an effect are effects that the log has with it as their parent. -/
theorem kid_blame {a b : St V} (K : Known a) (hi : InvE b) (m : Steps cf lv a b) {e x : Nat} {st0 : St V} (hx : x ∈ (a.effs e).kids)
    (hk : (b.effs x).kind ≠ .root) (h : New st0 b (.destroying e) ∨ New st0 b (.rerun e) ∨ New st0 b (.td e)) : Blame st0 b x := by
  obtain ⟨kd, m', h'⟩ := K.kids e x hx
  have h' := m.monoS.mem h'
  exact .inr (.inr ⟨kd, m', some e, h', by rw [← (hi.made _ _ _ _ h').2.1]; exact hk, .inr ⟨e, rfl, h⟩⟩)

section
variable {rec : Task V → St V → Res V} (H : Good cf rec) (F : Fine cf rec)
include H F

theorem fine_runE (c : Ctx) (e : Nat) (w : Why) (st : St V) (hi : InvE st) (hp : Pre (.runE c e w : Task V) st) (K : Known st) :
    Y cf c.td No st (body cf rec (.runE c e w) st).1 := by
  -- what `good_runE` proves about the states in between is proved again, as its statement does not name them
  unfold body; dsimp only
  split
  · exact .refl st
  rename_i hdf
  have k1 : Ok cf 0 st (clearKids e (st.emit (.rerun e))) := (noteOk st rfl).trans ((Mic.clearKids e).ok rfl rfl)
  have y1 : Y cf c.td No st (clearKids e (st.emit (.rerun e))) :=
    (Y.note st rfl rfl).trans lasts_no (.prim (lv := 0) (.clearKids e) (Nat.zero_le _) rfl ⟨log_same rfl, kids_set (x := e) rfl (fun _ h => by cases h)⟩)
  have hL : ∀ {a b : St V}, Ok cf 0 a b → Ok cf (lvl (.runE c e w : Task V)) a b := fun h => h.mono (Nat.zero_le _)
  have k2 := (H (.destroyL ⟨some e, c.ar, c.td⟩ (st.effs e).kids) _ (k1.inv hi) trivial).1
  have hkl : ∀ x, x ∈ (st.effs e).kids → x < st.ne := fun x hx => by
    obtain ⟨kd, m, h⟩ := K.kids e x hx; exact (hi.made _ _ _ _ h).1
  have y2 : Y cf c.td _ _ _ := F (.destroyL ⟨some e, c.ar, c.td⟩ (st.effs e).kids) _ (k1.inv hi) trivial (y1.kids K) (fun x hx => hkl x hx)
  have hrr : New st (clearKids e (st.emit (.rerun e))) (.rerun e) := .last rfl
  have y12 : Y cf c.td No st (rec (.destroyL ⟨some e, c.ar, c.td⟩ (st.effs e).kids) (clearKids e (st.emit (.rerun e)))).1 :=
    y1.join y2 (fun _ => .inl) (fun x hx => .inr (kid_blame K (k2.inv (k1.inv hi)) (k1.trans k2).steps hx.1 hx.2.2
      (.inr (.inl (hrr.left k2.steps.monoS)))))
  refine andThen_Y lasts_no y12 (fun o2 s2 e2 => ?_)
  rw [e2] at k2 y12
  have k12 := (hL k1).trans (hL k2)
  have i2 := k2.inv (k1.inv hi)
  have K2 := y12.kids K
  have k3 : Ok cf (lvl (.runE c e w : Task V)) s2
      (if w = .dirty then rec (.tear ⟨some e, c.ar, c.td⟩ e true) s2 else (s2, .ok .unit)).1 := by
    split
    · rename_i hw; subst hw; exact (H (.tear ⟨some e, c.ar, c.td⟩ e true) s2 i2 (fun h => by cases h)).1
    · exact .refl s2
  have y3 : Y cf c.td No s2 (if w = .dirty then rec (.tear ⟨some e, c.ar, c.td⟩ e true) s2 else (s2, .ok .unit)).1 := by
    split
    · exact F (.tear ⟨some e, c.ar, c.td⟩ e true) s2 i2 (fun h => by cases h) K2 trivial
    · exact .refl s2
  refine andThen_Y lasts_no y3 (fun o3 s3 e3 => ?_)
  have k13 : Ok cf (lvl (.runE c e w : Task V)) st s3 := by rw [e3] at k3; exact k12.trans k3
  have K3 : Known s3 := by rw [e3] at y3; exact y3.kids K2
  have i3 := k13.inv hi
  split
  · exact .refl s3
  rename_i hr
  have hr : ready w (s3.effs e) = true := by simpa using hr
  have ht : (s3.effs e).td = none := by
    unfold ready at hr
    cases w with
    | first => exact (i3.pend e (by simp at hr; exact hr.2)).1
    | resume => exact i3.susp e (by simp at hr; exact hr.2)
    | dirty =>
      rw [ite_eq_left rfl] at e3
      exact (H (.tear ⟨some e, c.ar, c.td⟩ e true) s2 i2 (fun h => by cases h)).2 o3 s3 e3
  have hd3 : (s3.effs e).dead = false := by
    unfold ready at hr; cases h : (s3.effs e).dead <;> simp_all
  have hmono : Mono st s3 := k13.steps.monoS
  have hsh : Shape st s3 := k13.shape
  have hmay : MayRun (lvl (.runE c e w : Task V)) s3 e := by
    unfold ready at hr; rw [hd3] at hr
    cases w with
    | first => exact .inl (by simpa using hr)
    | resume =>
      obtain ⟨hlt, d, hd, hm⟩ := hp
      exact .inr (.inl ⟨by simpa using hr, d, by rw [hsh.2]; exact hd, by rw [hmono.maker e hlt]; exact hm⟩)
    | dirty =>
      have hr' : (s3.effs e).deps ≠ [] ∧ (s3.effs e).pending = false := by simpa using hr
      exact .inr (.inr ⟨Nat.le_refl 1, hr'.1, hsh.nil hp, hr'.2⟩)
  have m4 : Mic cf (lvl (.runE c e w : Task V)) s3 (beginE e s3) := .beginE e hmay hd3 ht
  have y4 : Y cf c.td No s3 (beginE e s3) := .prim m4 (lvl_le _) rfl ⟨log_one rfl rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  have i4 := mic_invE m4 i3
  have hcx : CtxOk (ctxE c e (st.effs e).kind) (beginE e s3) := by
    intro d hd; unfold ctxE at hd; dsimp only at hd; split at hd <;> cases hd
  have y5 : Y cf c.td No _ _ := F (.exec (ctxE c e (st.effs e).kind) (st.effs e).fn) _ i4 trivial (y4.kids K3) hcx
  have k5 := (H (.exec (ctxE c e (st.effs e).kind) (st.effs e).fn) _ i4 trivial).1
  generalize rec (.exec (ctxE c e (st.effs e).kind) (st.effs e).fn) (beginE e s3) = q at k5 y5 ⊢
  have hb : (beginE e s3).runs = { id := s3.nr, rx := .eff e } :: s3.runs := rfl
  obtain ⟨F0, rest, hF, hid, hrx, hdn, hrest⟩ := shape_top hb k5.shape
  rw [hF]; dsimp only
  have y45 := y4.trans lasts_no y5
  have m6 : Mic cf 0 q.1 (commitE e F0 q.1) := .commitE e F0 rest hF hrx hdn
  have y6 : Y cf c.td No q.1 (commitE e F0 q.1) := by
    refine .prim m6 (Nat.zero_le _) ?_ ?_
    · unfold commitE; split <;> rfl
    · unfold commitE; split
      · exact ⟨log_same rfl, kids_same rfl⟩
      · exact ⟨log_same rfl, kids_set (x := e) rfl (fun _ h => h)⟩
  obtain ⟨G, hG, hGi, hGx, _, _, hGr, _⟩ := commitE_runs (e := e) hF
  have i6 := y6.inv (k5.inv i4)
  have K6 := y6.kids (y45.kids K3)
  have k7 : ∀ r1 : Res V, r1 = (if (q.1.effs e).dead then (commitE e F0 q.1, .ok .unit)
      else rec (.drop ⟨some e, c.ar, c.td⟩ (.eff e) (leaves (q.1.effs e).deps F0.acc))
        (addReacts (.eff e) (F0.acc.map (·.1)) (commitE e F0 q.1))) →
      Ok cf 0 (commitE e F0 q.1) r1.1 ∧ Y cf c.td No (commitE e F0 q.1) r1.1 := by
    intro r1 h; subst h; split
    · exact ⟨.refl _, .refl _⟩
    · have k := addReacts_ok (cf := cf) (lv := 0) (.eff e) (F0.acc.map (·.1)) (commitE e F0 q.1)
      have y := Y.addReacts (cf := cf) (td := c.td) lasts_no (.eff e) (F0.acc.map (·.1)) (commitE e F0 q.1)
      exact ⟨k.trans (H (.drop _ _ _) _ (k.inv i6) trivial).1,
        y.trans lasts_no (F (.drop ⟨some e, c.ar, c.td⟩ (.eff e) _) _ (k.inv i6) trivial (y.kids K6) trivial)⟩
  generalize (if (q.1.effs e).dead then ((commitE e F0 q.1, .ok .unit) : Res V)
      else rec (.drop ⟨some e, c.ar, c.td⟩ (.eff e) (leaves (q.1.effs e).deps F0.acc))
        (addReacts (.eff e) (F0.acc.map (·.1)) (commitE e F0 q.1))) = r1 at k7 ⊢
  obtain ⟨k7, y7⟩ := k7 r1 rfl
  have y47 : Y cf c.td No s3 r1.1 := (y45.trans lasts_no y6).trans lasts_no y7
  have ypop := y47.trans lasts_no (Y.popRun r1.1)
  obtain ⟨F', rest', hF', hid', hrx', _, _⟩ := shape_top hG k7.shape
  have hid' : F'.id = s3.nr := hid'.trans (hGi.trans hid)
  have hrx' : F'.rx = .eff e := hrx'.trans (hGx.trans hrx)
  split
  · exact ypop
  · exact ypop
  · split
    · rename_i p _ _ hd
      have m : Mic cf 0 r1.1 (endDead e F'.id r1.1) := .endDead e F' rest' hF' hrx' hd
      rw [hid'] at m
      have y9 : Y cf c.td No r1.1 (endDead e s3.nr r1.1) := by
        rcases mic_calm m with h | ⟨x, h⟩ | ⟨k, f, c', h⟩ | ⟨p, x, h⟩
        · exact .calm m (Nat.zero_le _) h
        · have := congrArg St.log h; simp [endDead, Pkg05DerivedEffects04.popRun, St.emit] at this
        · have := congrArg St.log h; simp [endDead, Pkg05DerivedEffects04.popRun, St.emit, newEff] at this
        · have := congrArg St.log h; unfold Pkg05DerivedEffects04.attach at this
          split at this <;> simp [endDead, Pkg05DerivedEffects04.popRun, St.emit, St.setE] at this
      have y49 := y47.trans lasts_no y9
      have hc : CtxOk (ctxT c) (endDead e s3.nr r1.1) := fun d hd => by cases hd
      have y10 : Y cf true No _ _ := F (.exec (ctxT c) p) _ (y49.inv i3) trivial (y49.kids K3) hc
      exact y49.trans lasts_no y10.inTd
    · rename_i p _ _ hd
      have m : Mic cf 0 r1.1 (setTd e F'.id p r1.1) := .setTd e F' rest' p hF' hrx' (by simpa using hd)
      rw [hid'] at m
      exact y47.trans lasts_no (.prim m (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_set (x := e) rfl (fun _ h => h)⟩)
  · exact ypop.trans lasts_no (Y.note _ rfl rfl)

theorem fine_evalD (c : Ctx) (d : Nat) (st : St V) (hi : InvE st) (hdn : d < st.nd) (K : Known st) :
    Y cf c.td No st (body cf rec (.evalD c d) st).1 := by
  unfold body; dsimp only
  split
  · exact .note st rfl rfl
  split
  · exact .refl st
  have k0 : Ok cf 0 st (st.emit (.renew d)) := noteOk st rfl
  have y0 : Y cf c.td No st (st.emit (.renew d)) := .note st rfl rfl
  obtain ⟨k1, p1⟩ := H (.destroyOwned ⟨(st.ders d).owner, c.ar, c.td⟩ d) _ (k0.inv hi) trivial
  have y1 : Y cf c.td _ _ _ := F (.destroyOwned ⟨(st.ders d).owner, c.ar, c.td⟩ d) _ (k0.inv hi) trivial (y0.kids K) trivial
  have y01 := y0.join (T := No) y1 (fun _ => .inl) (fun e he => .inr (by
    obtain ⟨k, p, h1, h2⟩ := he
    exact .inr (.inr ⟨k, some d, p, h1, h2, .inl ⟨d, rfl, (New.last rfl : New st (st.emit (.renew d)) _).left k1.steps.monoS⟩⟩)))
  refine andThen_Y lasts_no y01 (fun o1 s1 e1 => ?_)
  have ho : (s1.ders d).owned = [] := p1 o1 s1 e1
  have k1 := k0.trans k1
  rw [e1] at k1 y01
  have i1 := k1.inv hi
  have hd1 := Nat.lt_of_lt_of_le hdn k1.steps.monoS.nd
  have m2 : Mic cf 0 s1 (beginD d s1) := .beginD d ho
  have y2 : Y cf c.td No s1 (beginD d s1) := .prim m2 (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_same rfl⟩
  have i2 := mic_invE m2 i1
  have hcx : CtxOk (ctxD c (st.ders d).owner d) (beginD d s1) := by
    intro x hx; cases hx
    exact ⟨hd1, (steps_owner k1.steps d hdn).symm⟩
  have k3 := (H (.exec (ctxD c (st.ders d).owner d) (st.ders d).fn) _ i2 trivial).1
  have y3 : Y cf c.td No _ _ := F (.exec (ctxD c (st.ders d).owner d) (st.ders d).fn) _ i2 trivial (y2.kids (y01.kids K)) hcx
  generalize rec (.exec (ctxD c (st.ders d).owner d) (st.ders d).fn) (beginD d s1) = q at k3 y3 ⊢
  have hb : (beginD d s1).runs = { id := s1.nr, rx := .der d } :: s1.runs := rfl
  obtain ⟨F0, rest, hF, _, hrx, _, _⟩ := shape_top hb k3.shape
  rw [hF]; dsimp only
  have m4 : Mic cf 0 q.1 (commitD d F0 q.1) := .commitD d F0 rest hF hrx
  have y4 : Y cf c.td No q.1 (commitD d F0 q.1) := .prim m4 (Nat.zero_le _) rfl ⟨log_same rfl, kids_same rfl⟩
  have y14 := (y2.trans lasts_no y3).trans lasts_no y4
  have i4 := y14.inv i1
  have K4 := y14.kids (y01.kids K)
  have y5 : ∀ r1 : Res V, r1 = (if ((commitD d F0 q.1).ders d).conn then
        rec (.drop c (.der d) (leaves (q.1.ders d).deps F0.acc)) (addReacts (.der d) (F0.acc.map (·.1)) (commitD d F0 q.1))
      else (commitD d F0 q.1, .ok .unit)) → Y cf c.td No (commitD d F0 q.1) r1.1 := by
    intro r1 h; subst h; split
    · have y := Y.addReacts (cf := cf) (td := c.td) lasts_no (.der d) (F0.acc.map (·.1)) (commitD d F0 q.1)
      exact y.trans lasts_no (F (.drop c (.der d) _) _ (y.inv i4) trivial (y.kids K4) trivial)
    · exact .refl _
  generalize (if ((commitD d F0 q.1).ders d).conn then
        rec (.drop c (.der d) (leaves (q.1.ders d).deps F0.acc)) (addReacts (.der d) (F0.acc.map (·.1)) (commitD d F0 q.1))
      else ((commitD d F0 q.1, .ok .unit) : Res V)) = r1 at y5 ⊢
  have y6 := (y14.trans lasts_no (y5 r1 rfl)).trans lasts_no (Y.popRun r1.1)
  refine andThen_Y lasts_no y6 (fun o s h => ?_)
  have hs : s = popRun r1.1 := by have := congrArg Prod.fst h; exact this.symm
  have hdn' : d < s.nd := by rw [hs]; exact Nat.lt_of_lt_of_le hd1 y6.steps.monoS.nd
  exact (Y.setVal hdn' _).trans lasts_no (Y.note _ rfl rfl)

theorem fine_body : Fine cf (body cf rec) := by
  intro t st hi hp K hc
  have Hi : ∀ (t : Task V) (s : St V), InvE s → Pre t s → InvE (rec t s).1 := fun t s h1 h2 => (H t s h1 h2).1.inv h1
  cases t with
  | runE c e w => exact fine_runE H F c e w st hi hp K
  | evalD c d => exact fine_evalD H F c d st hi hp K
  | exec c p =>
    show Y cf c.td No st _
    have next : ∀ {s : St V} (p' : Prog V), Y cf c.td No st s → Y cf c.td No st (rec (.exec c p') s).1 :=
      fun p' h => h.trans lasts_no (F (.exec c p') _ (h.inv hi) trivial (h.kids K) (CtxOk.steps hc h.steps))
    cases p with
    | ret v => exact .refl st
    | retTd p => exact .refl st
    | throw x => exact .refl st
    | read u s k => exact next _ (F (.get c u s) st hi trivial K trivial)
    | write u i v k =>
      unfold body; dsimp only; split
      · exact next _ (.refl st)
      · split
        · exact next _ (.refl st)
        · exact next _ (.prim (lv := 0) (.setSrc i v) (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_same rfl⟩)
    | assign u d v k =>
      unfold body; dsimp only; split
      · exact next _ (.refl st)
      · split
        · rename_i hdn
          have y1 : Y cf c.td No _ _ := F (.update c d) st hi trivial K trivial
          split
          · exact next _ (y1.trans lasts_no (.setVal (Nat.lt_of_lt_of_le hdn y1.steps.monoS.nd) _))
          · exact next _ y1
        · exact next _ (.refl st)
    | mkSrc v k =>
      have h := calm_ownS c.ar.isSome (.src st.ns) { st with sval := fset st.sval st.ns v, ns := st.ns + 1 }
      exact next _ (.prim (lv := 0) (.newSrc _ v) (Nat.zero_le _) (ownS_effs _ _ _).2 ⟨h.log, h.kids⟩)
    | mkDer fn k =>
      have h := calm_ownS c.ar.isSome (.der st.nd) { st with ders := fset st.ders st.nd { fn := fn, owner := c.ae }, nd := st.nd + 1 }
      exact next _ (.prim (lv := 0) (.newDer _ fn c.ae) (Nat.zero_le _) (ownS_effs _ _ _).2 ⟨h.log, h.kids⟩)
    | mkEff kind fn k => exact next _ (F (.mk c kind fn) st hi trivial K hc)
    | stop e k =>
      unfold body; dsimp only; split
      · have y1 : Y cf c.td No st (st.emit (.stop e)) := .note st rfl rfl
        have hp' : Pre (.destroy c e : Task V) (st.emit (.stop e)) := fun _ _ => .inl (by simp [St.emit])
        have y2 : Y cf c.td _ _ _ := F (.destroy c e) _ (y1.inv hi) hp' (y1.kids K) trivial
        refine next _ (y1.join y2 (fun _ => .inl) (fun x hx => ?_))
        cases (show x = e from hx)
        exact .inr (.inl ((New.last rfl : New st (st.emit (.stop e)) _).left y2.steps.monoS))
      · exact next _ (.refl st)
    | say v nx => exact next _ (.note st rfl rfl)
  | get c u s =>
    show Y cf c.td No st _
    unfold body; dsimp only
    have y1 : Y cf c.td No st (if tracks c u s st = true then track s st else st) := by
      split
      · refine .prim (lv := 0) (.track s) (Nat.zero_le _) ?_ ?_
        · unfold track; split <;> rfl
        · unfold track; split
          · exact ⟨log_same rfl, kids_same rfl⟩
          · exact ⟨log_one rfl rfl, kids_same rfl⟩
      · exact .refl st
    refine y1.trans lasts_no ?_
    have i1 := y1.inv hi
    have K1 := y1.kids K
    generalize (if tracks c u s st = true then track s st else st) = s1 at i1 K1 ⊢
    have kst : ∀ (s2 : St V), Y cf c.td No s2 (if tracks c u s st = true then stampS s (s2.curVer s) s2 else s2) := by
      intro s2; split
      · exact .prim (lv := 0) (.stamp s) (Nat.zero_le _) rfl ⟨log_same rfl, kids_same rfl⟩
      · exact .refl s2
    cases s with
    | src i => exact kst s1
    | der d =>
      dsimp only; split
      · have y2 : Y cf c.td No s1 (if (!(s1.ders d).conn && !u && s1.connected c.ar) = true then connect d s1 else s1) := by
          split
          · exact .prim (lv := 0) (.connect d) (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_same rfl⟩
          · exact .refl s1
        have i2 := y2.inv i1
        have y3 : Y cf c.td No _ _ := F (.update c d) _ i2 trivial (y2.kids K1) trivial
        refine andThen_Y lasts_no (y2.trans lasts_no y3) (fun o3 s3 e3 => ?_)
        rw [e3] at y3
        refine andThen_Y lasts_no ?_ (fun o4 s4 e4 => kst s4)
        split
        · exact F (.reconn c d) s3 (y3.inv i2) trivial (y3.kids (y2.kids K1)) trivial
        · exact .refl s3
      · exact .refl s1
  | update c d =>
    show Y cf c.td No st _
    unfold body; dsimp only
    split
    · rename_i hdn
      split
      · exact F (.evalD c d) st hi hdn K trivial
      · have y1 : Y cf c.td No _ _ := F (.check c (st.ders d).deps) st hi trivial K trivial
        refine andThen_Y lasts_no y1 (fun o s1 e1 => ?_)
        rw [e1] at y1
        split
        · exact F (.evalD c d) s1 (y1.inv hi) (Nat.lt_of_lt_of_le hdn y1.steps.monoS.nd) (y1.kids K) trivial
        · exact .refl s1
    · exact .refl st
  | check c ps =>
    show Y cf c.td No st _
    cases ps with
    | nil => exact .refl st
    | cons p ps =>
      unfold body; dsimp only
      split
      · split
        · exact F (.check c ps) st hi trivial K trivial
        · exact .refl st
      · rename_i k _
        have y1 : Y cf c.td No _ _ := F (.update c k) st hi trivial K trivial
        refine andThen_Y lasts_no y1 (fun o s1 e1 => ?_)
        rw [e1] at y1
        split
        · exact F (.check c ps) s1 (y1.inv hi) trivial (y1.kids K) trivial
        · exact .refl s1
  | destroyOwned c d =>
    show Y cf c.td (Tg (.destroyOwned c d)) st _
    have hT := lasts_tg (cf := cf) (.destroyOwned c d : Task V)
    unfold body; dsimp only
    split
    · exact .refl st
    · rename_i e es ho
      obtain ⟨h1, h2, h3⟩ := hi.ownR d e (by rw [ho]; exact List.mem_cons_self)
      have hp' : Pre (.destroy c e : Task V) st := fun h => absurd h h1
      obtain ⟨k1, p1⟩ := H (.destroy c e) st hi hp'
      have y1 : Y cf c.td _ _ _ := F (.destroy c e) st hi hp' K trivial
      have y1 : Y cf c.td (Tg (.destroyOwned c d)) st (rec (.destroy c e) st).1 := by
        refine ⟨y1.steps, y1.kids, y1.made, fun x hx => (y1.dest x hx).elim (fun h => .inl ?_) .inr⟩
        cases (show x = e from h)
        obtain ⟨p, h⟩ := K.made e h3
        rw [h2] at h
        exact ⟨_, p, k1.steps.monoS.mem h, h1⟩
      refine andThen_Y hT y1 (fun o1 s1 e1 => ?_)
      have hd : (s1.effs e).dead = true := p1 o1 s1 e1
      rw [e1] at y1
      have y2 : Y cf c.td (Tg (.destroyOwned c d)) s1 (popOwned d e s1) :=
        .prim (lv := 0) (.popOwned d e hd) (Nat.zero_le _) rfl ⟨log_same rfl, kids_same rfl⟩
      have y12 := y1.trans hT y2
      exact y2.trans hT (F (.destroyOwned c d) _ (y12.inv hi) trivial (y12.kids K) trivial)
  | mk c kind fn =>
    show Y cf c.td No st _
    unfold body; dsimp only
    split
    · exact .refl st
    rename_i hv
    have y1 : Y cf c.td No st (newEff kind fn c st) := .create st hv hc
    have i1 := y1.inv hi
    have K1 := y1.kids K
    have hlt : st.ne < (newEff kind fn c st).ne := Nat.lt_succ_self _
    have hm : Ev.made st.ne kind (makerOf c st) c.ae ∈ (newEff kind fn c st).log := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    split
    · exact y1.trans lasts_no (.attach _ hlt hm)
    have y2 : Y cf c.td No _ _ := F (.runE c st.ne .first) _ i1 trivial K1 trivial
    have y12 := y1.trans lasts_no y2
    split
    · exact y12.trans lasts_no (.attach _ (Nat.lt_of_lt_of_le hlt y2.steps.monoS.ne) (y2.steps.monoS.mem hm))
    · have y3 : Y cf c.td No (rec (.runE c st.ne .first) (newEff kind fn c st)).1 _ := .note _ (e := .failed st.ne) rfl rfl
      have y13 := y12.trans lasts_no y3
      have hp' : Pre (.destroy c st.ne : Task V) ((rec (.runE c st.ne .first) (newEff kind fn c st)).1.emit (.failed st.ne)) :=
        fun _ _ => .inr (by simp [St.emit])
      have y4 : Y cf c.td _ _ _ := F (.destroy c st.ne) _ (y13.inv hi) hp' (y13.kids K) trivial
      refine andThen_Y lasts_no (y13.join y4 (fun _ => .inl) (fun x hx => ?_)) (fun o s e => .refl s)
      cases (show x = st.ne from hx)
      exact .inr (.inr (.inl (((New.last rfl : New _ (St.emit _ (.failed st.ne)) _).right y12.steps.monoS).left y4.steps.monoS)))
  | destroy c e =>
    have hT := lasts_tg (cf := cf) (.destroy c e : Task V)
    show Y cf c.td (Tg (.destroy c e)) st _
    unfold body; dsimp only
    split
    · exact .refl st
    rename_i hd
    have hd : (st.effs e).dead = false := by simpa using hd
    have y0 : Y cf c.td (Tg (.destroy c e)) st (st.emit (.destroying e)) := .destroying st rfl
    have y1 : Y cf c.td (Tg (.destroy c e)) st (clearKids e (st.emit (.destroying e))) :=
      y0.trans hT (.prim (lv := 0) (.clearKids e) (Nat.zero_le _) rfl ⟨log_same rfl, kids_set (x := e) rfl (fun _ h => by cases h)⟩)
    have hn : New st (clearKids e (st.emit (.destroying e))) (.destroying e) := .last rfl
    have i1 := y1.inv hi
    have hkl : ∀ x, x ∈ (st.effs e).kids → x < st.ne := fun x hx => by
      obtain ⟨kd, m, h⟩ := K.kids e x hx; exact (hi.made _ _ _ _ h).1
    have y2 : Y cf c.td _ _ _ := F (.destroyL c (st.effs e).kids) _ i1 trivial (y1.kids K) hkl
    have y12 := y1.join (T := Tg (.destroy c e)) y2 (fun _ => .inl) (fun x hx => .inr (kid_blame K (y2.inv i1) (y1.steps.trans y2.steps) hx.1 hx.2.2
      (.inl (hn.left y2.steps.monoS))))
    refine andThen_Y hT y12 (fun o2 s2 e2 => ?_)
    rw [e2] at y12
    have k2 := (H (.destroyL c (st.effs e).kids) _ i1 trivial).1
    rw [e2] at k2
    have hy2 : Ev.destroying e ∈ s2.log := k2.steps.monoS.mem hn.mem
    have i2 := y12.inv hi
    have K2 := y12.kids K
    have y3 : Y cf c.td No s2 (clearDeps e s2) := .prim (lv := 0) (.clearDeps e hy2) (Nat.zero_le _) rfl ⟨log_same rfl, kids_set (x := e) rfl (fun _ h => h)⟩
    have y4 : Y cf c.td No _ _ := F (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) _ (y3.inv i2) trivial (y3.kids K2) trivial
    have y34 := y3.trans lasts_no y4
    refine andThen_Y hT y34.weak (fun o3 s3 e3 => ?_)
    rw [e3] at y34
    have hy3 := y34.steps.monoS.mem hy2
    have i3 := y34.inv i2
    obtain ⟨k5, p5⟩ := H (.tear c e false) s3 i3 (fun _ => hy3)
    have y5 : Y cf c.td No _ _ := F (.tear c e false) s3 i3 (fun _ => hy3) (y34.kids K2) trivial
    refine andThen_Y hT y5.weak (fun o4 s4 e4 => ?_)
    have ht : (s4.effs e).td = none := p5 o4 s4 e4
    rw [e4] at k5
    exact Y.markDead (.markDead e ht (fun _ => k5.steps.monoS.mem hy3)
      (Pre.of_mono (y12.steps.trans (y34.steps.trans (k5.steps.mono (Nat.zero_le _)))).monoS hi hp hd))
  | destroyL c es =>
    have hT := lasts_tg (cf := cf) (.destroyL c es : Task V)
    show Y cf c.td (Tg (.destroyL c es)) st _
    cases es with
    | nil => exact .refl st
    | cons e es =>
      have hlt := hc e List.mem_cons_self
      have hrest : ∀ {s : St V}, Y cf c.td (Tg (.destroyL c (e :: es))) st s → Y cf c.td (Tg (.destroyL c (e :: es))) s (rec (.destroyL c es) s).1 := by
        intro s h
        have y : Y cf c.td _ _ _ := F (.destroyL c es) s (h.inv hi) trivial (h.kids K)
          (fun x hx => Nat.lt_of_lt_of_le (hc x (List.mem_cons_of_mem _ hx)) h.steps.monoS.ne)
        exact ⟨y.steps, y.kids, y.made, fun x hx => (y.dest x hx).imp (fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩) id⟩
      unfold body; dsimp only
      split
      · have y1 : Y cf c.td (Tg (.destroyL c (e :: es))) st (detach e st) :=
          .prim (lv := 0) (.detach e) (Nat.zero_le _) rfl ⟨log_same rfl, kids_set (x := e) rfl (fun _ h => h)⟩
        exact y1.trans hT (hrest y1)
      · rename_i hk
        have y1 : Y cf c.td _ _ _ := F (.destroy c e) st hi (fun h => absurd h hk) K trivial
        have M := y1.steps.monoS
        have y1 : Y cf c.td (Tg (.destroyL c (e :: es))) st (rec (.destroy c e) st).1 := by
          refine ⟨y1.steps, y1.kids, y1.made, fun x hx => (y1.dest x hx).imp (fun h => ?_) id⟩
          cases (show x = e from h)
          exact ⟨List.mem_cons_self, Nat.lt_of_lt_of_le hlt M.ne, by rw [M.kind e hlt]; exact hk⟩
        refine andThen_Y hT y1 (fun o1 s1 e1 => ?_)
        rw [e1] at y1
        exact hrest y1
  | tear c e w =>
    show Y cf c.td No st _
    unfold body; dsimp only
    split
    · exact .refl st
    · rename_i p ht
      have hs : (st.effs e).td.isSome = true := by rw [ht]; rfl
      have y1 : Y cf c.td No st (if w then takeTd e st else takeTdDead e st) := by
        cases w with
        | true => exact .prim (.takeTd e (Nat.le_refl 1) hs) (by omega) rfl ⟨log_one rfl rfl, kids_set (x := e) rfl (fun _ h => h)⟩
        | false => exact .prim (lv := 0) (.takeTdDead e hs (hp rfl)) (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_set (x := e) rfl (fun _ h => h)⟩
      have y2 : Y cf true No _ _ := F (.exec (ctxT c) p) _ (y1.inv hi) trivial (y1.kids K) (fun d hd => by cases hd)
      exact y1.trans lasts_no y2.inTd
  | drop c rx ss =>
    show Y cf c.td No st _
    cases ss with
    | nil => exact .refl st
    | cons s ss =>
      unfold body; dsimp only
      cases s with
      | src i => exact F (.drop c rx ss) st hi trivial K trivial
      | der k =>
        dsimp only
        have y1 : Y cf c.td No st (delReact rx k st) := .prim (lv := 0) (.delReact rx k) (Nat.zero_le _) rfl ⟨log_same rfl, kids_same rfl⟩
        refine y1.trans lasts_no ?_
        have i1 := y1.inv hi
        have K1 := y1.kids K
        generalize delReact rx k st = s1 at i1 K1 ⊢
        split
        · have y2 : Y cf c.td No s1 (disconnect k s1) := .prim (lv := 0) (.disconnect k) (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_same rfl⟩
          have i2 := y2.inv i1
          have y3 : Y cf c.td No _ _ := F (.suspend c (s1.ders k).owned) _ i2 trivial (y2.kids K1) trivial
          have y23 := y2.trans lasts_no y3
          refine andThen_Y lasts_no y23 (fun o3 s3 e3 => ?_)
          rw [e3] at y23
          have i3 := y23.inv i1
          have K3 := y23.kids K1
          have y4 : Y cf c.td No _ _ := F (.drop c (.der k) ((s3.ders k).deps.map (·.sig))) _ i3 trivial K3 trivial
          refine andThen_Y lasts_no y4 (fun o4 s4 e4 => ?_)
          rw [e4] at y4
          exact F (.drop c rx ss) _ (y4.inv i3) trivial (y4.kids K3) trivial
        · exact F (.drop c rx ss) _ i1 trivial K1 trivial
  | suspend c es =>
    show Y cf c.td No st _
    cases es with
    | nil => exact .refl st
    | cons e es =>
      unfold body; dsimp only
      split
      · exact F (.suspend c es) st hi trivial K trivial
      · rename_i p ht
        have y1 : Y cf c.td No st (suspE e st) :=
          .prim (lv := 0) (.suspE e (by rw [ht]; rfl)) (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_set (x := e) rfl (fun _ h => by cases h)⟩
        have hn : New st (suspE e st) (.td e) := .last rfl
        have y2 : Y cf c.td No _ _ := F (.exec (ctxS c) p) _ (y1.inv hi) trivial (y1.kids K) (fun d hd => by cases hd)
        have y12 := y1.trans lasts_no y2
        have n12 : New st (rec (.exec (ctxS c) p) (suspE e st)).1 (.td e) := hn.left y2.steps.monoS
        refine andThen_acc y12 (fun o2 s2 e2 => ?_)
        rw [e2] at y12 n12
        have i2 := y12.inv hi
        have y3 : Y cf c.td No _ _ := F (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) _ i2 trivial (y12.kids K) trivial
        have y13 := y12.trans lasts_no y3
        have n13 := n12.left y3.steps.monoS
        refine andThen_acc y13 (fun o3 s3 e3 => ?_)
        rw [e3] at y13 n13
        have i3 := y13.inv hi
        have hkl : ∀ x, x ∈ (st.effs e).kids → x < s3.ne := fun x hx => by
          obtain ⟨kd, m, h⟩ := K.kids e x hx
          exact Nat.lt_of_lt_of_le (hi.made _ _ _ _ h).1 y13.steps.monoS.ne
        have y4 : Y cf c.td _ _ _ := F (.destroyL c (st.effs e).kids) _ i3 trivial (y13.kids K) hkl
        have y14 := y13.join (T := No) y4 (fun _ => .inl) (fun x hx => .inr (kid_blame K (y4.inv i3) (y13.steps.trans y4.steps) hx.1 hx.2.2
          (.inr (.inr (n13.left y4.steps.monoS)))))
        refine andThen_acc y14 (fun o4 s4 e4 => ?_)
        rw [e4] at y14
        exact y14.trans lasts_no (F (.suspend c es) _ (y14.inv hi) trivial (y14.kids K) trivial)
  | resume c es =>
    show Y cf c.td No st _
    obtain ⟨d, hd, hp⟩ := hp
    cases es with
    | nil => exact .refl st
    | cons e es =>
      have he := hp e List.mem_cons_self
      unfold body; dsimp only
      split
      · have hp' : Pre (.runE c e .resume : Task V) st := ⟨he.1, d, hd, he.2⟩
        have y1 : Y cf c.td No _ _ := F (.runE c e .resume) st hi hp' K trivial
        have k1 := (H (.runE c e .resume) st hi hp').1
        refine andThen_Y lasts_no y1 (fun o1 s1 e1 => ?_)
        rw [e1] at k1 y1
        have m := k1.steps.monoS
        refine F (.resume c es) _ (k1.inv hi) ⟨d, by rw [k1.shape.2]; exact hd, fun x hx => ?_⟩ (y1.kids K) trivial
        have := hp x (List.mem_cons_of_mem _ hx)
        exact ⟨Nat.lt_of_lt_of_le this.1 m.ne, by rw [m.maker x this.1]; exact this.2⟩
      · exact F (.resume c es) st hi ⟨d, hd, fun x hx => hp x (List.mem_cons_of_mem _ hx)⟩ K trivial
  | reconn c d =>
    show Y cf c.td No st _
    unfold body; dsimp only
    have y1 : Y cf c.td No st (beginRec d st) := .prim (lv := 0) (.beginRec d) (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_same rfl⟩
    have y2 : Y cf c.td No _ _ := F (.resume c (st.ders d).owned) _ (y1.inv hi) ⟨d, List.mem_cons_self, fun e he => by
      have := hi.ownR d e he; exact ⟨this.2.2, this.2.1⟩⟩ (y1.kids K) trivial
    have y3 : Y cf c.td No st (endRec (rec (.resume c (st.ders d).owned) (beginRec d st)).1) :=
      (y1.trans lasts_no y2).trans lasts_no (.prim (lv := 0) .endRec (Nat.zero_le _) rfl ⟨log_same rfl, kids_same rfl⟩)
    refine andThen_Y lasts_no y3 (fun o s3 e3 => ?_)
    have y3 : Y cf c.td No st s3 := by have := congrArg Prod.fst e3; simp only at this; rw [← this]; exact y3
    have y4 : Y cf c.td No s3 (if (s3.ders d).conn = true then s3 else connect d s3) := by
      split
      · exact .refl s3
      · exact .prim (lv := 0) (.connect d) (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_same rfl⟩
    exact y4.trans lasts_no (F (.relink c d (s3.ders d).deps) _ (y4.inv (y3.inv hi)) trivial (y4.kids (y3.kids K)) trivial)
  | relink c d ps =>
    show Y cf c.td No st _
    cases ps with
    | nil => exact .refl st
    | cons p ps =>
      unfold body; dsimp only
      have y1 : Y cf c.td No st (addReact (.der d) p.sig st) := Y.addReacts lasts_no (.der d) [p.sig] st
      refine y1.trans lasts_no ?_
      have i1 := y1.inv hi
      have K1 := y1.kids K
      generalize addReact (.der d) p.sig st = s1 at i1 K1 ⊢
      split
      · exact F (.relink c d ps) _ i1 trivial K1 trivial
      · split
        · exact F (.relink c d ps) _ i1 trivial K1 trivial
        · rename_i k _ _
          have y2 : Y cf c.td No _ _ := F (.reconn c k) _ i1 trivial K1 trivial
          refine andThen_Y lasts_no y2 (fun o s2 e2 => ?_)
          rw [e2] at y2
          exact F (.relink c d ps) _ (y2.inv i1) trivial (y2.kids K1) trivial
  | trav es =>
    show Y cf false No st _
    have hp : st.runs = [] := hp
    cases es with
    | nil => exact .refl st
    | cons e es =>
      unfold body; dsimp only
      split
      · exact F (.trav es) st hi hp K trivial
      have m1 : Mic cf 2 st (reach e st) := .reach e (Nat.le_refl 2)
      have y1 : Y cf false No st (reach e st) := .prim m1 (by omega) rfl ⟨log_same rfl, kids_same rfl⟩
      refine y1.trans lasts_no ?_
      have i1 := y1.inv hi
      have K1 := y1.kids K
      have n1 : (reach e st).runs = [] := hp
      generalize reach e st = s1 at i1 n1 K1 ⊢
      split
      · have y2 : Y cf false No _ _ := F (.check .top (s1.effs e).deps) _ i1 trivial K1 trivial
        have k2 := (H (.check .top (s1.effs e).deps) _ i1 trivial).1
        refine andThen_Y lasts_no y2 (fun o2 s2 e2 => ?_)
        rw [e2] at k2 y2
        have i2 := k2.inv i1
        have n2 := k2.shape.nil n1
        have K2 := y2.kids K1
        have k3 : Ok cf 1 s2 (runDirty rec e o2 s2).1 ∧ Y cf false No s2 (runDirty rec e o2 s2).1 := by
          unfold runDirty; split
          · exact ⟨(H (.runE .top e .dirty) s2 i2 n2).1, F (.runE .top e .dirty) s2 i2 n2 K2 trivial⟩
          · exact ⟨.refl s2, .refl s2⟩
        refine andThen_Y lasts_no k3.2 (fun o3 s3 e3 => ?_)
        rw [e3] at k3
        exact F (.trav ((s3.effs e).kids ++ es)) s3 (k3.1.inv i2) (k3.1.shape.nil n2) (k3.2.kids K2) trivial
      · exact F (.trav ((s1.effs e).kids ++ es)) _ i1 n1 K1 trivial
  | users es =>
    show Y cf false No st _
    have hp : st.runs = [] := hp
    cases es with
    | nil => exact .refl st
    | cons e es =>
      unfold body; dsimp only
      split
      · exact F (.users es) st hi hp K trivial
      split
      · have k1 := (H (.runE .top e .first) st hi trivial).1
        have y1 : Y cf false No _ _ := F (.runE .top e .first) st hi trivial K trivial
        refine andThen_Y lasts_no y1 (fun o1 s1 e1 => ?_)
        rw [e1] at k1 y1
        exact F (.users es) _ (k1.inv hi) (k1.shape.nil hp) (y1.kids K) trivial
      · have k2 := (H (.check .top (st.effs e).deps) _ hi trivial).1
        have y2 : Y cf false No _ _ := F (.check .top (st.effs e).deps) _ hi trivial K trivial
        refine andThen_Y lasts_no y2 (fun o2 s2 e2 => ?_)
        rw [e2] at k2 y2
        have i2 := k2.inv hi
        have n2 := k2.shape.nil hp
        have K2 := y2.kids K
        have k3 : Ok cf 1 s2 (runDirty rec e o2 s2).1 ∧ Y cf false No s2 (runDirty rec e o2 s2).1 := by
          unfold runDirty; split
          · exact ⟨(H (.runE .top e .dirty) s2 i2 n2).1, F (.runE .top e .dirty) s2 i2 n2 K2 trivial⟩
          · exact ⟨.refl s2, .refl s2⟩
        refine andThen_Y lasts_no k3.2 (fun o3 s3 e3 => ?_)
        rw [e3] at k3
        exact F (.users es) s3 (k3.1.inv i2) (k3.1.shape.nil n2) (k3.2.kids K2) trivial
  | round =>
    show Y cf false No st _
    have hp : st.runs = [] := hp
    unfold body; dsimp only
    have y1 : Y cf false No st (beginRound st) := .prim (.beginRound (Nat.le_refl 3)) (Nat.le_refl 3) rfl ⟨log_same rfl, kids_same rfl⟩
    have i1 := y1.inv hi
    have k2 := (H (.trav st.roots) _ i1 hp).1
    have y2 : Y cf false No _ _ := F (.trav st.roots) _ i1 hp (y1.kids K) trivial
    have y12 := y1.trans lasts_no y2
    refine andThen_Y lasts_no y12 (fun o2 s2 e2 => ?_)
    rw [e2] at k2 y12
    have i2 := y12.inv hi
    have n2 : s2.runs = [] := k2.shape.nil hp
    have k3 := (H (.trav s2.all) _ i2 n2).1
    have y3 : Y cf false No _ _ := F (.trav s2.all) _ i2 n2 (y12.kids K) trivial
    refine andThen_Y lasts_no y3 (fun o3 s3 e3 => ?_)
    rw [e3] at k3 y3
    have n3 : s3.runs = [] := k3.shape.nil n2
    have y4 : Y cf false No s3 (endTrav s3) := .prim (.endTrav (Nat.le_refl 3)) (Nat.le_refl 3) rfl ⟨log_same rfl, kids_same rfl⟩
    exact y4.trans lasts_no (F (.users _) _ (y4.inv (y3.inv i2)) n3 (y4.kids (y3.kids (y12.kids K))) trivial)
  | flush =>
    show Y cf false No st _
    have hp : st.runs = [] := hp
    unfold body; dsimp only
    have k1 := (H .round st hi hp).1
    have y1 : Y cf false No _ _ := F .round st hi hp K trivial
    refine andThen_Y lasts_no y1 (fun o s1 e1 => ?_)
    rw [e1] at k1 y1
    split
    · exact .refl s1
    · exact F .flush _ (k1.inv hi) (k1.shape.nil hp) (y1.kids K) trivial
end

/-- **What every operation does to the effects**, for every program and every amount of resources: only roots are created
  while a teardown function that RunTeardown calls is running; the parent of what a derived creates is its owner; and
  what is destroyed has a reason. -/
theorem go_fine (cf : Cfg V) (n : Nat) : Fine cf (go cf n) := by
  induction n with
  | zero => intro t st _ _ _ _; exact .refl st
  | succ n ih => exact fine_body (go_good cf n) ih

/-! ### Histories -/

theorem init_known (cf : Cfg V) : Known (init cf) := ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩

theorem step_fine {st : St V} (h : Rest st) (K : Known st) (n : Nat) (o : Op V) : Y cf false No st (step cf n o st) := by
  cases o with
  | handler p =>
    have y : Y cf false No _ _ := go_fine cf n (.exec .top p) st h.inv.e trivial K (fun d hd => by cases hd)
    exact y.trans lasts_no (.note _ rfl rfl)
  | flush =>
    have y : Y cf false No _ _ := go_fine cf n .flush st h.inv.e h.runs K trivial
    exact (y.trans lasts_no (.prim (.endTrav (Nat.le_refl 3)) (Nat.le_refl 3) rfl ⟨log_same rfl, kids_same rfl⟩)).trans lasts_no (.note _ rfl rfl)

theorem steps_fine (n : Nat) (ops : List (Op V)) : ∀ {st : St V}, Rest st → Known st → Y cf false No st (steps cf n ops st) := by
  induction ops with
  | nil => intro st _ _; exact .refl st
  | cons o ops ih =>
    intro st h K
    have y := step_fine (cf := cf) h K n o
    exact y.trans lasts_no (ih (steps_ok (cf := cf) n [o] st h).2 (y.kids K))

theorem steps_known (cf : Cfg V) (n : Nat) (ops : List (Op V)) : Known (steps cf n ops (init cf)) :=
  (steps_fine n ops (init_rest cf) (init_known cf)).kids (init_known cf)

/-! ### effect.in-teardown -/

/-- **effect.in-teardown for the whole call**: from the call of a teardown function by RunTeardown (or by RunEffect, for
  an effect that was destroyed during its run) until it returns or throws, no effect other than a root is created: not
  by the teardown function `p`, whatever it does and catches, nor by a derived that it evaluates, nor in the function of
  a root that it creates. -/
theorem teardown_call_creates {n : Nat} {c : Ctx} {p : Prog V} {st st' : St V} {r : Except (Err V) (Out V)} (hi : InvE st) (K : Known st)
    (h : go cf n (.exec (ctxT c) p) st = (st', r)) {e : Nat} {k : EKind} {m q : Option Nat} (hn : New st st' (.made e k m q)) :
    k = .root := by
  have y := go_fine cf n (.exec (ctxT c) p) st hi trivial K (fun d hd => by cases hd)
  rw [h] at y
  by_cases hk : k = .root
  · exact hk
  · exact absurd (y.made e k m q hn hk).1 (by simp [tdOf, ctxT])

/-- The same for RunTeardown. -/
theorem run_teardown_creates {n : Nat} {c : Ctx} {x : Nat} {w : Bool} {st st' : St V} {r : Except (Err V) (Out V)} (hi : InvE st)
    (K : Known st) (hy : w = false → Ev.destroying x ∈ st.log) (h : go cf n (.tear c x w) st = (st', r)) {e : Nat} {k : EKind}
    {m q : Option Nat} (hn : New st st' (.made e k m q)) : k = .root := by
  cases n with
  | zero => cases h; exact absurd hn New.irrefl
  | succ n =>
    change body cf (go cf n) (.tear c x w) st = _ at h
    unfold body at h; dsimp only at h
    split at h
    · cases h; exact absurd hn New.irrefl
    · rename_i p ht
      have hs : (st.effs x).td.isSome = true := by rw [ht]; rfl
      have y1 : Y cf false No st (if w then takeTd x st else takeTdDead x st) := by
        cases w with
        | true => exact .prim (.takeTd x (Nat.le_refl 1) hs) (by omega) rfl ⟨log_one rfl rfl, kids_set (x := x) rfl (fun _ h => h)⟩
        | false => exact .prim (lv := 0) (.takeTdDead x hs (hy rfl)) (Nat.zero_le _) rfl ⟨log_one rfl rfl, kids_set (x := x) rfl (fun _ h => h)⟩
      have M := (go_ok h (y1.inv hi) trivial).steps.monoS
      rcases New.split y1.steps.monoS M hn with hn | hn
      · have : (if w then takeTd x st else takeTdDead x st).log = st.log ++ [.td x] := by cases w <;> rfl
        exact absurd (log_one this rfl _ hn) (by simp [loud])
      · exact teardown_call_creates (y1.inv hi) (y1.kids K) h hn

/-! ### effect.unowned-derived, effect.owned-derived -/

/-- **An effect that a derived creates is a child of the owner of the derived**, in every history (with
  `effect_has_parent`: so the owner is not null). -/
theorem made_by_owner (cf : Cfg V) (n : Nat) (ops : List (Op V)) {e d : Nat} {k : EKind} {p : Option Nat}
    (h : Ev.made e k (some d) p ∈ (steps cf n ops (init cf)).log) (hk : k ≠ .root) :
    p.isSome = true ∧ p = ((steps cf n ops (init cf)).ders d).owner := by
  have y := steps_fine (cf := cf) n ops (init_rest cf) (init_known cf)
  obtain ⟨_, h1, h2⟩ := y.made e k (some d) p ⟨(steps cf n ops (init cf)).log, by simp [init], h⟩ hk
  exact ⟨h1, (h2 d rfl).2⟩

/-- **effect.unowned-derived for every history**: a derived whose owner is null creates no effect other than a root,
  whatever reads it, and whatever its function catches. -/
theorem unowned_creates_none (cf : Cfg V) (n : Nat) (ops : List (Op V)) {d : Nat}
    (ho : ((steps cf n ops (init cf)).ders d).owner = none) {e : Nat} {k : EKind} {p : Option Nat}
    (h : Ev.made e k (some d) p ∈ (steps cf n ops (init cf)).log) : k = .root := by
  by_cases hk : k = .root
  · exact hk
  · obtain ⟨h1, h2⟩ := made_by_owner cf n ops h hk
    rw [h2, ho] at h1; cases h1

/-! ### Why an effect is destroyed -/

/-- **An effect is destroyed only for a reason** (`Blame`), in every history. -/
theorem destroyed_why (n : Nat) (ops : List (Op V)) {st : St V} (h : Rest st) (K : Known st) {e : Nat}
    (hd : New st (steps cf n ops st) (.destroying e)) : Blame st (steps cf n ops st) e :=
  ((steps_fine n ops h K).dest e hd).resolve_left id

theorem mic_dead {a b : St V} (m : Mic cf lv a b) (e : Nat) (he : e < a.ne) :
    (b.effs e).dead = (a.effs e).dead ∨ Ev.destroying e ∈ b.log := by
  have S : b.effs = a.effs → (b.effs e).dead = (a.effs e).dead ∨ Ev.destroying e ∈ b.log := fun h => .inl (by rw [h])
  have X : ∀ (x : Nat) (r : ER V), b.effs = fset a.effs x r → r.dead = (a.effs x).dead →
      (b.effs e).dead = (a.effs e).dead ∨ Ev.destroying e ∈ b.log := by
    intro x r hb h
    left; rw [hb]
    by_cases hx : e = x
    · subst hx; rw [fset_same]; exact h
    · rw [fset_ne _ _ hx]
  cases m with
  | newSrc tr v => exact S (ownS_effs _ _ _).1
  | newDer tr fn ae => exact S (ownS_effs _ _ _).1
  | newEff kind fn c hv => exact .inl (congrArg ER.dead (fset_ne _ _ (by omega)))
  | attach p x _ =>
    cases p with
    | some p => exact X p _ rfl rfl
    | none => exact S rfl
  | track s => exact S (by unfold track; split <;> rfl)
  | beginE x hm hd ht => exact X x _ rfl rfl
  | commitE x F rest hr hx hc =>
    by_cases hd : (a.effs x).dead = true
    · exact S (by unfold commitE; rw [ite_eq_left hd])
    · exact X x { a.effs x with deps := resolve a F.acc } (by unfold commitE; rw [ite_eq_right hd]; rfl) rfl
  | setVal d r hd => exact S (by unfold setVal; split <;> rfl)
  | addReact rx s => exact S (by unfold addReact; repeat' split
                                 all_goals rfl)
  | takeTd x hl ht => exact X x _ rfl rfl
  | takeTdDead x ht hy => exact X x _ rfl rfl
  | setTd x F rest p hr hx hd => exact X x _ rfl rfl
  | suspE x ht => exact X x _ rfl rfl
  | clearKids x => exact X x _ rfl rfl
  | detach x => exact X x _ rfl rfl
  | clearDeps x hy => exact X x _ rfl rfl
  | markDead x ht hy hr =>
    by_cases hd : (a.effs x).dead = true
    · exact S (by unfold markDead; rw [ite_eq_left hd])
    · by_cases hx : e = x
      · subst hx
        exact .inr ((mic_monoS (cf := cf) (lv := lv) (.markDead e ht hy hr)).mem (hy (by simpa using hd)))
      · exact .inl (by unfold markDead; rw [ite_eq_right hd]; exact congrArg ER.dead (fset_ne _ _ hx))
  | _ => exact S rfl

theorem steps_dead {a b : St V} (h : Steps cf lv a b) {e : Nat} (he : e < a.ne) (ha : (a.effs e).dead = false)
    (hb : (b.effs e).dead = true) : Ev.destroying e ∈ b.log := by
  induction h with
  | refl => rw [ha] at hb; cases hb
  | @snoc b c h m ih =>
    rcases mic_dead m e (Nat.lt_of_lt_of_le he h.monoS.ne) with h' | h'
    · exact (mic_monoS m).mem (ih (by rw [← h']; exact hb))
    · exact h'

theorem New.of_mem {a b : St V} {x : Ev V} (m : Mono a b) (h : x ∈ b.log) (hn : x ∉ a.log) : New a b x := by
  obtain ⟨l, hl⟩ := m.log
  refine ⟨l, hl, ?_⟩
  rw [hl] at h
  exact (List.mem_append.mp h).resolve_left hn

/-! ### effect.owned-derived.reconnect, effect.owned-derived.disconnect.no-teardown -/

/-- **effect.owned-derived.reconnect, the read, with the reason of the exception**: the read that connects `d` calls the
  function of every suspended effect of `d`, unless the read destroys the effect because `d` is evaluated again, its
  parent runs again or is destroyed, or its creation threw (`Blame`): connecting the derived is no reason. -/
theorem reconnect_runs {n : Nat} {c : Ctx} {d : Nat} {st st' : St V} {o : Out V} (hi : InvE st) (K : Known st)
    (hc : (st.ders d).conn = false) (hr : st.connected c.ar = true) (hv : (st.ders d).val.isSome = true)
    (h : go cf (n + 1) (.get c false (.der d)) st = (st', .ok o)) {e : Nat} (he : e ∈ (st.ders d).owned) (hs : (st.effs e).susp = true)
    (hl : (st.effs e).dead = false) (hy : Ev.destroying e ∉ st.log) :
    (∃ r, New st st' (.start e r)) ∨ Blame st st' e := by
  obtain ⟨h1, h2, h3⟩ := hi.ownR d e he
  refine ((read_reconnects hi hc hr hv h).2 e h3 h2 h1 hs).imp id (fun hd => ?_)
  have y := go_fine cf (n + 1) (.get c false (.der d)) st hi trivial K trivial
  rw [h] at y
  exact (y.dest e (.of_mem y.steps.monoS (steps_dead y.steps h3 hl hd) hy)).resolve_left id

/-- **A change of a source that the last run of `e` read runs `e` again in the next flush, with the reason of the
  exception**: between two operations, `e` has run, with the recorded version `v` of source `i` (`T`: its run returned a
  teardown function). Any operations follow, after which the source has a newer version, and then a flush that ends
  normally. The function of `e` is called, unless `e` is destroyed for one of the reasons of `Blame`, or, only if its run
  returned a teardown function, it is suspended. -/
theorem change_runs_ops {n m : Nat} {ops : List (Op V)} {a st' : St V} {o : Out V} (h : Rest a) (K : Known a) (hK : KidsOk a)
    (hf : go cf m .flush (steps cf n ops a) = (st', .ok o)) {e : Nat} (he : e < a.ne) (hk : (a.effs e).kind ≠ .root) {T : Bool}
    (hc : Core a e (a.effs e).deps T) (hy : Ev.destroying e ∉ a.log) {i v : Nat} (hp : ⟨.src i, v⟩ ∈ (a.effs e).deps)
    (hv : v < (steps cf n ops a).sver i) :
    (∃ r, New a st' (.start e r)) ∨ Blame a st' e ∨
    (T = true ∧ (st'.effs e).susp = true ∧ ((a.effs e).susp = true ∨ New a st' (.td e))) := by
  obtain ⟨k1, r1⟩ := steps_ok (cf := cf) n ops a h
  have y1 := steps_fine (cf := cf) n ops h K
  have y2 := go_fine cf m .flush _ r1.inv.e r1.runs (y1.kids K) trivial
  rw [hf] at y2
  have y : Y cf false No a st' := y1.trans lasts_no y2
  rcases change_runs k1 h.inv hK r1.runs hf he hk hc hp hv with h' | h' | h'
  · exact .inl h'
  · exact .inr (.inl ((y.dest e (.of_mem y.steps.monoS h' hy)).resolve_left id))
  · exact .inr (.inr h')

/-- **effect.owned-derived.disconnect.no-teardown for a history, with the reason of the exception** (`no_teardown_runs`):
  the disconnection of the derived is no reason for the effect not to run. -/
theorem no_teardown_runs_why {st st' : St V} (h : Rest st) (K : Known st) (hK : KidsOk st) {e d : Nat} (_hd : (st.ders d).conn = false)
    (ho : e ∈ (st.ders d).owned) (hl : (st.effs e).dead = false) (hp : (st.effs e).pending = false) (hs : (st.effs e).susp = false)
    (ht : (st.effs e).td = none) (hy : Ev.destroying e ∉ st.log) {i v : Nat} (hdep : ⟨.src i, v⟩ ∈ (st.effs e).deps) (u : Bool) (w : V)
    (hw : cf.eqv w (st.sval i) = false) {n m : Nat} {o : Out V}
    (hf : go cf m .flush (step cf (n + 2) (.handler (.write u i w (fun _ => .ret w))) st) = (st', .ok o)) :
    (∃ r, New st st' (.start e r)) ∨ Blame st st' e := by
  have hstep : step cf (n + 2) (.handler (.write u i w (fun _ => .ret w))) st = (setSrc i w st).emit (.out none) := by
    unfold step; dsimp only
    rw [write_ok (c := .top) (show checkMutation .top u (.src i) st = none from rfl), hw]
    rfl
  have hown := h.inv.e.ownR d e ho
  have hrun : e ∉ running st := by unfold running; rw [h.runs]; exact List.not_mem_nil
  have hv : v < (steps cf (n + 2) [.handler (.write u i w (fun _ => .ret w))] st).sver i := by
    show v < (step cf (n + 2) (.handler (.write u i w (fun _ => .ret w))) st).sver i
    rw [hstep]; exact (write_newer h.inv i w hdep).2
  rcases change_runs_ops (n := n + 2) (ops := [.handler (.write u i w (fun _ => .ret w))]) h K hK hf hown.2.2 hown.1 (T := false)
    ⟨hl, hp, hrun, .inl ⟨hs, rfl, .inl ht⟩⟩ hy hdep hv with h | h | ⟨h, _⟩
  · exact .inl h
  · exact .inr h
  · cases h

end SvelteReactivity.Pkg05DerivedEffects04
