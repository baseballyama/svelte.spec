/-
  Annex D.1, package 06-props-08: when the callback of `$inspect(...).with(...)` is called
  (inspect.with.init, inspect.with.update, inspect.with.callback-evaluation, inspect.exception,
  inspect.array-method), as theorems about the trace of events of every program (`runCode`).

  `Pres w w'` is what any part of a program does to the `$inspect` effects that exist: their closures
  stay, `initial` never becomes true again, the trace only grows, and it grows by whole runs
  (`Blocks`): the inspected expressions, the callback expression, the call.

  Clause references: sec-evaluateinspect, sec-inspect-rune-client, sec-set, sec-markreactions,
  sec-reactivity-effect-kinds.
-/
import SvelteReactivity.Pkg06Props08

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props08

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P]

/-! ### Events -/

/-- The event belongs to the `$inspect` number `i` (sec-inspect-rune-client). -/
def Ev.of (i : Nat) : Ev P → Prop
  | .thunk j => j = i
  | .cbExpr j => j = i
  | .call j _ _ _ => j = i
  | _ => False

/-- The event is one of an `$inspect` effect, not one of the program (sec-inspect-rune-client). -/
def Ev.insp : Ev P → Prop
  | .thunk _ => True
  | .cbExpr _ => True
  | .call _ _ _ _ => True
  | _ => False

/-- The events of one run of the `$inspect` number `i` (sec-evaluateinspect), `b` telling whether it has
  the `.with` form: the evaluation of the inspected expressions, then, if they complete, that of the
  callback expression, then, if its value is a function `f`, one call of it. -/
inductive Block (b : Bool) (i : Nat) : List (Ev P) → Prop
  | threw : Block b i [.thunk i]
  | noFn : b = true → Block b i [.thunk i, .cbExpr i]
  | called (f : Nat) (args : List (XJ P)) (h : H P) : b = true → Block b i [.thunk i, .cbExpr i, .call i f args h]
  | plain (f : Nat) (args : List (XJ P)) (h : H P) : b = false → Block b i [.thunk i, .call i f args h]

/-- A trace made of whole runs of `$inspect` effects and events of the program (sec-inspect-rune-client);
  `w b i` says that the `$inspect` number `i` exists and whether it has the `.with` form. -/
inductive Blocks (F : Nat → Bool → Prop) : List (Ev P) → Prop
  | nil : Blocks F []
  | prog (e : Ev P) (l : List (Ev P)) : ¬ e.insp → Blocks F l → Blocks F (e :: l)
  | run (b : Bool) (i : Nat) (a l : List (Ev P)) : F i b → Block b i a → Blocks F l → Blocks F (a ++ l)

theorem Blocks.append {F : Nat → Bool → Prop} {a b : List (Ev P)} (ha : Blocks F a) (hb : Blocks F b) : Blocks F (a ++ b) := by
  induction ha with
  | nil => exact hb
  | prog e l he _ ih => exact .prog e _ he ih
  | run b i a l hF h1 _ ih => rw [List.append_assoc]; exact .run b i a _ hF h1 ih

theorem Blocks.mono {F G : Nat → Bool → Prop} (hFG : ∀ i b, F i b → G i b) {a : List (Ev P)} (ha : Blocks F a) : Blocks G a := by
  induction ha with
  | nil => exact .nil
  | prog e l he _ ih => exact .prog e _ he ih
  | run b i a l hF h1 _ ih => exact .run b i a _ (hFG i b hF) h1 ih

/-- One run of the eager effect gives the events of a block (sec-evaluateinspect). -/
theorem inspRun_block (C : Ctx P) (i : Nat) (I : Inspect P) (b : Bool) (h : H P) (σ : Nat → SV P) :
    Block I.withType i (inspRun C i I b h σ).evs := by
  unfold inspRun
  dsimp only
  split
  · exact .threw
  · split
    · exact .threw
    · split
      · rename_i hw
        split
        · exact .noFn hw
        · split
          · exact .noFn hw
          · split
            · exact .called _ _ _ hw
            · exact .called _ _ _ hw
      · rename_i hw
        have hw : I.withType = false := by simpa using hw
        split
        · exact .plain _ _ _ hw
        · exact .plain _ _ _ hw

theorem Block.of {b : Bool} {i : Nat} {a : List (Ev P)} (h : Block b i a) : ∀ e ∈ a, e.of i ∧ e.insp := by
  cases h <;> simp [Ev.of, Ev.insp]

/-! ### What a program keeps -/

/-- The `$inspect` number `i` exists, and `b` tells whether it has the `.with` form. -/
def W.form (w : W P) (i : Nat) (b : Bool) : Prop := ∃ x : Insp P, w.insps[i]? = some x ∧ x.I.withType = b

/-- What every part of a program does to the `$inspect` effects (sec-evaluateinspect): see the header.
  With a mutating Array method running (`w.deferred`), it runs none of those that exist, keeps their
  dependencies, and leaves dirty the ones that are (inspect.array-method). -/
structure Pres (w w' : W P) : Prop where
  deferred : w'.deferred = w.deferred
  insps : ∀ (i : Nat) (x : Insp P), w.insps[i]? = some x → ∃ x' : Insp P, w'.insps[i]? = some x' ∧ x'.I = x.I ∧ (x.initial = false → x'.initial = false) ∧
    (w.deferred = true → x'.initial = x.initial ∧ x'.rcd.deps = x.rcd.deps ∧ x'.rcd.seen = x.rcd.seen ∧ (x.rcd.stale = true → x'.rcd.stale = true))
  trace : ∃ l, w'.trace = w.trace ++ l ∧ Blocks w'.form l ∧ (w.deferred = true → ∀ i, i < w.insps.length → ∀ e ∈ l, ¬ e.of i)

theorem Pres.refl (w : W P) : Pres w w :=
  ⟨rfl, fun _ x hx => ⟨x, hx, rfl, id, fun _ => ⟨rfl, rfl, rfl, id⟩⟩, [], by simp, .nil, by simp⟩

theorem lt_of_some {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : i < l.length := (List.getElem?_eq_some_iff.mp h).1

theorem Pres.len {w w' : W P} (a : Pres w w') : w.insps.length ≤ w'.insps.length := by
  rcases Nat.lt_or_ge w'.insps.length w.insps.length with h | h
  · obtain ⟨x', hx', _⟩ := a.insps w'.insps.length _ (List.getElem?_eq_getElem h)
    exact absurd (lt_of_some hx') (Nat.lt_irrefl _)
  · exact h

theorem Pres.form {w w' : W P} (a : Pres w w') {i : Nat} {b : Bool} (h : w.form i b) : w'.form i b := by
  obtain ⟨x, hx, hb⟩ := h
  obtain ⟨x', hx', hI, _⟩ := a.insps i x hx
  exact ⟨x', hx', by rw [hI]; exact hb⟩

theorem Pres.trans {w1 w2 w3 : W P} (a : Pres w1 w2) (b : Pres w2 w3) : Pres w1 w3 := by
  refine ⟨b.deferred.trans a.deferred, fun i x hx => ?_, ?_⟩
  · obtain ⟨y, hy, h1, h2, h3⟩ := a.insps i x hx
    obtain ⟨z, hz, k1, k2, k3⟩ := b.insps i y hy
    refine ⟨z, hz, k1.trans h1, fun h => k2 (h2 h), fun hd => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := h3 hd
    obtain ⟨b1, b2, b3, b4⟩ := k3 (a.deferred.trans hd)
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, fun h => b4 (a4 h)⟩
  · obtain ⟨l1, e1, h1, q1⟩ := a.trace
    obtain ⟨l2, e2, h2, q2⟩ := b.trace
    refine ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], (h1.mono (fun _ _ => b.form)).append h2, fun hd i hi e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact q1 hd i hi e he
    · exact q2 (a.deferred.trans hd) i (Nat.lt_of_lt_of_le hi a.len) e he

/-- A step that touches neither the `$inspect` effects nor the trace. -/
theorem Pres.same {w w' : W P} (hd : w'.deferred = w.deferred) (hi : w'.insps = w.insps) (ht : w'.trace = w.trace) : Pres w w' :=
  ⟨hd, fun i x hx => ⟨x, by rw [hi]; exact hx, rfl, id, fun _ => ⟨rfl, rfl, rfl, id⟩⟩, [], by rw [ht, List.append_nil], .nil, by simp⟩

/-- A step that adds an event of the program to the trace. -/
theorem Pres.event {w w' : W P} (hd : w'.deferred = w.deferred) (hi : w'.insps = w.insps) (e : Ev P) (he : ¬ e.insp)
    (ht : w'.trace = w.trace ++ [e]) : Pres w w' :=
  ⟨hd, fun i x hx => ⟨x, by rw [hi]; exact hx, rfl, id, fun _ => ⟨rfl, rfl, rfl, id⟩⟩, [e], ht, .prog e [] he .nil,
    fun _ i _ e' h' => by
      simp only [List.mem_singleton] at h'; subst h'
      cases e' <;> simp_all [Ev.of, Ev.insp]⟩

theorem lset_get {α : Type} (l : List α) (i j : Nat) (a : α) (h : i < l.length) :
    (lset l i a)[j]? = if j = i then some a else l[j]? := by
  by_cases hj : j = i
  · subst hj; rw [ite_eq_left rfl]; exact lset_self l j a _ (List.getElem?_eq_getElem h)
  · rw [ite_eq_right hj]; exact lset_getElem?_ne l i j a hj

/-- A run of the `$inspect` number `i` appends its block and keeps the others. -/
theorem runInsp_pres (C : Ctx P) (i : Nat) (x : Insp P) (w : W P) (hx : w.insps[i]? = some x) (hd : w.deferred = false) :
    Pres w (runInsp C i x w).2 := by
  have hlt := lt_of_some hx
  have hget : ∀ j, (runInsp C i x w).2.insps[j]? = if j = i then some _ else w.insps[j]? := fun j => lset_get _ _ _ _ hlt
  refine ⟨rfl, fun j y hy => ?_, (inspRun C i x.I x.initial (w.enter .eager) w.σ).evs, rfl, ?_, by simp [hd]⟩
  · rw [hget]
    by_cases hj : j = i
    · subst hj; rw [hx] at hy; cases hy
      exact ⟨_, ite_eq_left rfl, rfl, fun h => by simp [h], by simp [hd]⟩
    · exact ⟨y, by rw [ite_eq_right hj]; exact hy, rfl, id, fun _ => ⟨rfl, rfl, rfl, id⟩⟩
  · have hF : (runInsp C i x w).2.form i x.I.withType := ⟨_, (hget _).trans (ite_eq_left rfl), rfl⟩
    have := Blocks.run (F := (runInsp C i x w).2.form) _ i _ [] hF (inspRun_block C i x.I x.initial (w.enter .eager) w.σ) .nil
    rwa [List.append_nil] at this

theorem runDirty_pres (C : Ctx P) : ∀ (is : List Nat) (w : W P), w.deferred = false → Pres w (runDirty C is w).2
  | [], w, _ => Pres.refl w
  | i :: is, w, hd => by
    unfold runDirty
    split
    · exact runDirty_pres C is w hd
    · rename_i x hx
      split
      · have h1 := runInsp_pres C i x w hx hd
        split
        · rename_i heq; rw [heq] at h1; exact h1
        · rename_i heq; rw [heq] at h1
          exact h1.trans (runDirty_pres C is _ (h1.deferred.trans hd))
      · exact runDirty_pres C is w hd

theorem settle_pres (C : Ctx P) (w : W P) : Pres w (settle C w).2 := by
  unfold settle
  split
  · exact Pres.refl w
  · rename_i h; exact runDirty_pres C _ w (by simpa using h)

theorem after_get {α : Type} (E : Env P) (m : M P α) (w : W P) (i : Nat) (x : Insp P) (hx : w.insps[i]? = some x) :
    (after E m w).insps[i]? = some { x with rcd := x.rcd.mark (changes (eqs E) w.σ (m w.h)) } := by
  simp [after, hx]

theorem after_pres {α : Type} (E : Env P) (m : M P α) (w : W P) : Pres w (after E m w) :=
  ⟨rfl, fun i x hx => ⟨_, after_get E m w i x hx, rfl, id, fun _ => ⟨rfl, rfl, rfl, fun h => by simp [Rec.mark, h]⟩⟩,
    [], by simp [after], .nil, by simp⟩

theorem opStep_pres {α : Type} (C : Ctx P) (m : M P α) (w : W P) : Pres w (opStep C m w).2 := by
  unfold opStep
  dsimp only
  split
  · exact after_pres C.E m w
  · have h := (after_pres C.E m w).trans (settle_pres C (after C.E m w))
    split <;> (rename_i heq; rw [heq] at h; exact h)

/-- `$inspect` adds an effect and, if no method is running, its first block. -/
theorem push_pres {w w' : W P} (C : Ctx P) (x : Insp P) (h : w' = (runInsp C w.insps.length x { w with insps := w.insps ++ [x] }).2) : Pres w w' := by
  subst h
  have hlt : w.insps.length < (w.insps ++ [x]).length := by simp
  have hget : ∀ j, (runInsp C w.insps.length x { w with insps := w.insps ++ [x] }).2.insps[j]? =
      if j = w.insps.length then some _ else (w.insps ++ [x])[j]? := fun j => lset_get _ _ _ _ hlt
  refine ⟨rfl, fun j y hy => ?_, _, rfl, ?_, fun _ i hi e he => ?_⟩
  · have hj := lt_of_some hy
    rw [hget, ite_eq_right (Nat.ne_of_lt hj), List.getElem?_append_left hj]
    exact ⟨y, hy, rfl, id, fun _ => ⟨rfl, rfl, rfl, id⟩⟩
  · have hF : (runInsp C w.insps.length x { w with insps := w.insps ++ [x] }).2.form w.insps.length x.I.withType :=
      ⟨_, (hget _).trans (ite_eq_left rfl), rfl⟩
    have := Blocks.run (F := (runInsp C w.insps.length x { w with insps := w.insps ++ [x] }).2.form) _ _ _ [] hF
      (inspRun_block C w.insps.length x.I x.initial (W.enter { w with insps := w.insps ++ [x] } .eager) w.σ) .nil
    rwa [List.append_nil] at this
  · have := (inspRun_block C w.insps.length x.I x.initial (W.enter { w with insps := w.insps ++ [x] } .eager) w.σ).of e he
    intro h
    have h2 := this.1
    cases e <;> simp only [Ev.of] at h h2 <;> omega

theorem evalInspect_pres (C : Ctx P) (I : Inspect P) (w : W P) : Pres w (evalInspect C I w).2 := by
  have h := push_pres C (w := w) ⟨I, true, ⟨[], w.cur, true⟩⟩ rfl
  unfold evalInspect
  dsimp only
  split <;> (rename_i heq; rw [heq] at h; exact h)

/-- Entering and leaving a mutating Array method around steps that keep the effects (inspect.array-method). -/
theorem Pres.method {w q : W P} (h : Pres { w with deferred := true } q) : Pres w { q with deferred := w.deferred } := by
  obtain ⟨_, h2, l, h3, h4, h5⟩ := h
  refine ⟨rfl, fun i x hx => ?_, l, h3, h4, fun _ => h5 rfl⟩
  obtain ⟨x', k1, k2, k3, k4⟩ := h2 i x hx
  exact ⟨x', k1, k2, k3, fun _ => k4 rfl⟩

theorem endMethod_pres {α : Type} (C : Ctx P) (d : Bool) (r : Except Err α) (w : W P) :
    Pres { w with deferred := d } (endMethod C d r w).2 := by
  have h := settle_pres C { w with deferred := d }
  unfold endMethod
  split <;> (rename_i heq; rw [heq] at h; exact h)

/-- **What every program keeps (sec-inspect-rune-client).** Every program, in every state, given that
  `flushSync()` does the same. -/
theorem runCode_pres (C : Ctx P) (fl : W P → Option Err × W P) (hf : ∀ w, Pres w (fl w).2) :
    ∀ (c : Code P) (w : W P), Pres w (runCode C fl c w).2 := by
  intro c
  induction c with
  | done r => exact fun w => Pres.refl w
  | op m k ih => exact fun w => (opStep_pres C m w).trans (ih _ _)
  | say vs k ih =>
    intro w; unfold runCode
    refine Pres.trans ?_ (ih _)
    exact Pres.event rfl rfl (.say vs w.h) (by simp [Ev.insp]) rfl
  | inspect I k ih => exact fun w => (evalInspect_pres C I w).trans (ih _ _)
  | defer b k ihb ihk =>
    exact fun w => ((ihb { w with deferred := true }).method.trans (endMethod_pres C w.deferred _ _)).trans (ihk _ _)
  | derived f k ih =>
    intro w; unfold runCode
    refine Pres.trans ?_ (ih _ _)
    exact Pres.same rfl rfl rfl
  | effect b k ih =>
    intro w; unfold runCode
    refine Pres.trans ?_ (ih _)
    exact Pres.same rfl rfl rfl
  | flush k ih =>
    intro w
    have h := hf w
    unfold runCode
    split
    · rename_i heq; rw [heq] at h; exact h.trans (ih _)
    · rename_i heq; rw [heq] at h; exact h

theorem runEffect_pres (run : W P → Except Err (XJ P) × W P) (hr : ∀ w, Pres w (run w).2) (e : Nat) (x : Eff P) (w : W P) :
    Pres w (runEffect run e x w).2 := by
  unfold runEffect
  dsimp only
  have h1 : Pres w { w with h := w.enter .effect, runs := w.runs + 1, reads := [], trace := w.trace ++ [.effect e], effs := lset w.effs e ⟨x.body, ⟨[], w.cur, false⟩⟩ } := Pres.event rfl rfl (.effect e) (by simp [Ev.insp]) rfl
  exact (h1.trans (hr _)).trans (Pres.same rfl rfl rfl)

theorem runEffects_pres (E : Env P) (run : Nat → W P → Except Err (XJ P) × W P) (hr : ∀ b w, Pres w (run b w).2) :
    ∀ (es : List Nat) (w : W P), Pres w (runEffects E run es w).2
  | [], w => Pres.refl w
  | e :: es, w => by
    unfold runEffects
    split
    · exact runEffects_pres E run hr es w
    · rename_i x _
      split
      · have h1 := runEffect_pres (run x.body) (hr x.body) e x w
        split
        · rename_i heq; rw [heq] at h1; exact h1
        · rename_i heq; rw [heq] at h1; exact h1.trans (runEffects_pres E run hr es _)
      · exact runEffects_pres E run hr es w

/-- `flushSync()` keeps the same (sec-flush). -/
theorem flushN_pres (C : Ctx P) (B : Nat → Code P) : ∀ (n : Nat) (w : W P), Pres w (flushN C B n w).2
  | 0, w => Pres.refl w
  | n + 1, w => by
    unfold flushN
    split
    · have h1 := runEffects_pres C.E (fun b w => runCode C (flushN C B n) (B b) w)
        (fun b w => runCode_pres C _ (flushN_pres C B n) (B b) w) (List.range w.effs.length) w
      split
      · rename_i heq; rw [heq] at h1; exact h1
      · rename_i heq; rw [heq] at h1; exact h1.trans (flushN_pres C B n _)
    · exact Pres.refl w

/-- Every program whose user effects have the functions `B` (sec-inspect-rune-client). -/
theorem program_pres (C : Ctx P) (B : Nat → Code P) (n : Nat) (c : Code P) (w : W P) :
    Pres w (runCode C (flushN C B n) c w).2 := runCode_pres C _ (flushN_pres C B n) c w

end SvelteReactivity.Pkg06Props08
