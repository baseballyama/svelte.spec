/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: what each part of the machine of
  `SvelteRender/Pkg11Bindings05Page.lean` leaves unchanged, and the induction principles for the setups, a flush
  and the microtasks.

  * `Shown`: the element shows the bound value as `bind:value` writes it.
  * `setups_inv`, `flush_inv`: a property that holds before and that each part keeps holds afterwards.
  * `flush_done`: after a flush without error no effect is scheduled and no content is stale.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.Pkg11Bindings05Page

namespace SvelteRender.Pkg11Bindings05

open SvelteRender.BindEvents

variable {V : Type}

/-! ## Elements -/

@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (x : α) : upd f i x i = x := by simp [upd]
@[simp] theorem upd_other {α : Type} (f : Nat → α) (i j : Nat) (x : α) (h : j ≠ i) : upd f i x j = f j := by
  simp [upd, h]

@[simp] theorem setVal_type (H : Host V) (s : String) (e : El V) : (e.setVal H s).type = e.type := by
  unfold El.setVal; split <;> rfl
@[simp] theorem setVal_content (H : Host V) (s : String) (e : El V) : (e.setVal H s).content = e.content := by
  unfold El.setVal; split <;> rfl
@[simp] theorem setVal_checked (H : Host V) (s : String) (e : El V) : (e.setVal H s).checked = e.checked := by
  unfold El.setVal; split <;> rfl

/-- The `value` property after it has been set (HTML). -/
theorem setVal_val (H : Host V) (s : String) (e : El V) (h : e.ownValue = true) :
    (e.setVal H s).val H = H.san e.type s := by
  have h' : ({ e with value := some (H.san e.type s), entry := "", writes := e.writes ++ [s] } : El V).ownValue = true := h
  unfold El.setVal; rw [ite_eq_left h]; unfold El.val; rw [ite_eq_left h']; rfl

/-- Setting the `value` property does not set the attribute (bind.value.property). -/
theorem setVal_attrs (H : Host V) (s : String) (e : El V) (h : e.ownValue = true) :
    (e.setVal H s).attrs = e.attrs := by
  unfold El.setVal; rw [ite_eq_left h]

/-- The value of a type with a value of its own is always sanitized. -/
theorem val_dflt_san (J : JsOps V) (H : Host V) (hH : HLaws J H) (e : El V) (hs : ∀ s, e.value = some s → H.san e.type s = s)
    (h : e.ownValue = true) : H.san e.type (e.val H) = e.val H := by
  unfold El.val; rw [ite_eq_left h]
  cases hv : e.value with
  | none => exact hH.san_idem _ _
  | some s => exact hs s hv

theorem strict_text (J : JsOps V) (L : JLaws J) {v : V} {s : String} (h : J.strictEq v (J.str s) = true) (hint : Hint) :
    textOf J hint v = some s := by rw [L.cong_text _ _ hint h, L.textOf_str]

theorem strict_symm (J : JsOps V) (L : JLaws J) (a b : V) : J.strictEq a b = J.strictEq b a := L.base.strictEq_symm a b

theorem strict_str (J : JsOps V) (L : JLaws J) (a b : String) : J.strictEq (J.str a) (J.str b) = (a == b) :=
  L.base.strictEq_str a b

theorem nullish_str (J : JsOps V) (L : JLaws J) (s : String) : J.nullish (J.str s) = false := L.base.nullish_str s

/-- The element shows the bound value `v` as the binding effect of `bind:value` leaves it (sec-bindvalue step 5): the
    value property is the String of `v`, sanitized, or it is one that the effect does not write: a number in another
    form, an empty date for a falsy value, or the same String. -/
def Shown (J : JsOps V) (H : Host V) (v : V) (e : El V) : Prop :=
  (∃ s, outText J v = some s ∧ e.val H = H.san e.type s) ∨
  (e.numLike = true ∧ J.strictEq v (toBound J (e.val H)) = true) ∨
  (e.type = "date" ∧ J.toBool v = false ∧ e.val H = "") ∨
  J.strictEq v (J.str (e.val H)) = true

theorem numLike_iff (e : El V) : e.numLike = true ↔ e.type = "number" ∨ e.type = "range" := by
  simp [El.numLike]

/-- What the binding effect of `bind:value` gives when it does not throw (sec-bindvalue step 5): the element as it is,
    when that shows the bound value already, or with the value property set to the String of the bound value. -/
theorem valueEffect_ok {J : JsOps V} {H : Host V} {dev : Bool} {v : V} {e e' : El V}
    (h : valueEffect J H dev v e = .ok e') :
    (e' = e ∧ ((e.numLike = true ∧ J.strictEq v (toBound J (e.val H)) = true) ∨
        (e.type = "date" ∧ J.toBool v = false ∧ e.val H = "") ∨ J.strictEq v (J.str (e.val H)) = true)) ∨
      ∃ s, outText J v = some s ∧ e' = e.setVal H s := by
  unfold valueEffect at h
  split at h
  · cases h
  · split at h
    · rename_i h1; injection h with h; simp only [Bool.and_eq_true] at h1; exact .inl ⟨h.symm, .inl h1⟩
    · split at h
      · rename_i h1; injection h with h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
        exact .inl ⟨h.symm, .inr (.inl ⟨h1.1.1, h1.1.2, h1.2⟩)⟩
      · split at h
        · rename_i h1; injection h with h; exact .inl ⟨h.symm, .inr (.inr h1)⟩
        · split at h
          · rename_i s hs; injection h with h; exact .inr ⟨s, hs, h.symm⟩
          · cases h

theorem valueEffect_shown {J : JsOps V} {H : Host V} {dev : Bool} {v : V} {e e' : El V} (ho : e.ownValue = true)
    (h : valueEffect J H dev v e = .ok e') : Shown J H v e' := by
  rcases valueEffect_ok h with ⟨rfl, h1⟩ | ⟨s, hs, rfl⟩
  · exact .inr h1
  · exact .inl ⟨s, hs, by rw [setVal_val H s e ho, setVal_type]⟩

/-- After the listener has assigned the value of an input, the input shows the bound value, whatever it is
    (bind.value.input-event, bind.value.number). -/
theorem conv_shown (J : JsOps V) (H : Host V) (e : El V) (v : V)
    (h : J.strictEq v (e.conv J (e.val H)) = true) : Shown J H v e := by
  unfold El.conv at h
  split at h
  · rename_i hn; exact .inr (.inl ⟨hn, h⟩)
  · exact .inr (.inr (.inr h))

/-! ## [[Set]] -/

@[simp] theorem setVar_els (E : Env V) (b : Nat) (v : V) (p : Page V) : (setVar E b v p).els = p.els := by
  unfold setVar; split <;> rfl
@[simp] theorem setVar_micro (E : Env V) (b : Nat) (v : V) (p : Page V) : (setVar E b v p).micro = p.micro := by
  unfold setVar; split <;> rfl
@[simp] theorem setVar_error (E : Env V) (b : Nat) (v : V) (p : Page V) : (setVar E b v p).error = p.error := by
  unfold setVar; split <;> rfl
@[simp] theorem setVar_resync (E : Env V) (b : Nat) (v : V) (p : Page V) : (setVar E b v p).resync = p.resync := by
  unfold setVar; split <;> rfl
@[simp] theorem setVar_rejected (E : Env V) (b : Nat) (v : V) (p : Page V) : (setVar E b v p).rejected = p.rejected := by
  unfold setVar; split <;> rfl
/-- Each call of [[Set]] is recorded with the value assigned. -/
@[simp] theorem setVar_sets (E : Env V) (b : Nat) (v : V) (p : Page V) : (setVar E b v p).sets = p.sets ++ [(b, v)] := by
  unfold setVar; split <;> rfl

/-- After [[Set]] the variable has the value, or keeps one that is strictly equal to it (state.equality.strict). -/
theorem setVar_vars (E : Env V) (b : Nat) (v : V) (p : Page V) :
    (setVar E b v p).vars b = v ∨ E.J.strictEq v ((setVar E b v p).vars b) = true := by
  unfold setVar; split
  · rename_i h; exact .inr h
  · exact .inl (by simp)

/-- [[Set]] with the case in which the variable keeps its value made explicit. -/
theorem setVar_vars' (E : Env V) (b : Nat) (v : V) (p : Page V) :
    (setVar E b v p).vars b = v ∨ (E.J.strictEq v (p.vars b) = true ∧ (setVar E b v p).vars b = p.vars b) := by
  unfold setVar; split
  · rename_i h; exact .inr ⟨h, rfl⟩
  · exact .inl (by simp)

theorem setVar_other (E : Env V) (b b' : Nat) (v : V) (p : Page V) (h : b' ≠ b) :
    (setVar E b v p).vars b' = p.vars b' := by
  unfold setVar; split
  · rfl
  · simp [h]

/-- An effect that is not scheduled after [[Set]] was not scheduled before, and the variable it reads has not
    changed. -/
theorem setVar_clean (E : Env V) (b : Nat) (v : V) (p : Page V) (i : Nat) (hi : i < E.n)
    (h : (setVar E b v p).dirty i = false) :
    p.dirty i = false ∧ (setVar E b v p).vars (E.ctl i).var = p.vars (E.ctl i).var := by
  unfold setVar at h ⊢; split
  · rename_i hc; rw [ite_eq_left hc] at h; exact ⟨h, rfl⟩
  · rename_i hc; rw [ite_eq_right hc] at h
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
    refine ⟨h.1, ?_⟩
    rcases h.2 with h2 | h2
    · exact absurd hi h2
    · simp [h2]

/-- [[Set]] of a variable schedules nothing for an element that is bound to another one. -/
theorem setVar_dirty_other (E : Env V) (b : Nat) (v : V) (p : Page V) (i : Nat) (h : (E.ctl i).var ≠ b) :
    (setVar E b v p).dirty i = p.dirty i := by
  unfold setVar; split
  · rfl
  · simp [h]

theorem setVar_dirty_mono (E : Env V) (b : Nat) (v : V) (p : Page V) (i : Nat) (h : p.dirty i = true) :
    (setVar E b v p).dirty i = true := by
  unfold setVar; split
  · exact h
  · simp [h]

/-! ## The binding effects -/

theorem setChecked_self (i : Nat) (c : Bool) (p : Page V) :
    (setChecked i c p).els i = { p.els i with checked := some c } := by simp [setChecked]

/-- `setChecked` changes at most the checkedness of an element. -/
theorem setChecked_form (i : Nat) (c : Bool) (p : Page V) (j : Nat) :
    (setChecked i c p).els j = p.els j ∨ ∃ d, (setChecked i c p).els j = { p.els j with checked := some d } := by
  unfold setChecked
  dsimp only
  split
  · rename_i h; subst h; exact .inr ⟨c, rfl⟩
  · split
    · exact .inr ⟨false, rfl⟩
    · exact .inl rfl

theorem setChecked_other (i : Nat) (c : Bool) (p : Page V) (j : Nat) (hj : j ≠ i) (hr : (p.els j).type ≠ "radio") :
    (setChecked i c p).els j = p.els j := by
  unfold setChecked
  simp [hj, mates, hr]

/-- The binding effect of an element changes another element at most in its checkedness, and only a radio
    button. -/
theorem effect_other (E : Env V) (h : Bool) (i : Nat) (p : Page V) (j : Nat) (hj : j ≠ i) :
    (effectBody E h i p).els j = p.els j ∨
      ∃ d, (effectBody E h i p).els j = { p.els j with checked := some d } := by
  unfold effectBody
  dsimp only
  split
  · split
    · exact .inl (by simp [setEl, hj])
    · exact .inl rfl
  · exact setChecked_form i _ p j
  · split
    · exact .inl rfl
    · exact setChecked_form i _ p j
  · exact .inl (by simp [setEl, hj])
  · split
    · exact .inl (by simp [setEl, hj])
    · exact .inl (by simp [setEl, hj])
    · exact .inl rfl
  · exact .inl rfl

theorem effect_other_eq (E : Env V) (h : Bool) (i : Nat) (p : Page V) (j : Nat) (hj : j ≠ i)
    (hr : (p.els j).type ≠ "radio") : (effectBody E h i p).els j = p.els j := by
  unfold effectBody
  dsimp only
  split
  · split <;> simp [setEl, hj]
  · exact setChecked_other i _ p j hj hr
  · split
    · rfl
    · exact setChecked_other i _ p j hj hr
  · simp [setEl, hj]
  · split <;> simp [setEl, hj]
  · rfl

/-- The binding effect of an element keeps its type. -/
theorem effect_type (E : Env V) (h : Bool) (i : Nat) (p : Page V) (j : Nat) :
    ((effectBody E h i p).els j).type = (p.els j).type := by
  by_cases hj : j = i
  · subst hj
    unfold effectBody
    dsimp only
    split
    · split
      · rename_i e' he
        rcases valueEffect_ok he with ⟨rfl, _⟩ | ⟨s, _, rfl⟩ <;> simp [setEl]
      · rfl
    · simp [setChecked]
    · split
      · rfl
      · simp [setChecked]
    · simp only [setEl, upd_same, filesEffect]; split <;> rfl
    · split
      · rename_i e' he
        simp only [setEl, upd_same]
        unfold contentEffect at he
        split at he
        · simp at he; rw [← he]
        · split at he
          · simp at he
          · split at he
            · simp at he; rw [← he]
            · simp at he
      · rename_i e' w he
        simp only [setVar_els, setEl, upd_same]
        unfold contentEffect at he
        split at he
        · simp at he
        · split at he
          · simp at he; rw [← he.1]
          · split at he <;> simp at he
      · rfl
    · rfl
  · rcases effect_other E h i p j hj with h' | ⟨d, h'⟩ <;> rw [h']

/-- Outside hydration, a binding effect queues no microtask. -/
theorem effect_micro (E : Env V) (i : Nat) (p : Page V) : (effectBody E false i p).micro = p.micro := by
  unfold effectBody; dsimp only
  split
  · split <;> rfl
  · rfl
  · rfl
  · rfl
  · split <;> simp [setEl]
  · rfl

/-- A binding effect registers no resynchronisation. -/
theorem effect_resync (E : Env V) (h : Bool) (i : Nat) (p : Page V) : (effectBody E h i p).resync = p.resync := by
  unfold effectBody; dsimp only
  split
  · split <;> rfl
  · rfl
  · split <;> rfl
  · rfl
  · split <;> simp [setEl]
  · rfl

/-- The binding effect of an element bound to another variable than `b` does not assign `b`. -/
theorem effect_vars_other (E : Env V) (h : Bool) (i : Nat) (p : Page V) (b : Nat) (hb : (E.ctl i).var ≠ b) :
    (effectBody E h i p).vars b = p.vars b := by
  unfold effectBody; dsimp only
  split
  · split <;> rfl
  · rfl
  · split <;> rfl
  · rfl
  · split
    · rfl
    · rw [setVar_other _ _ _ _ _ (Ne.symm hb)]; rfl
    · rfl
  · rfl

/-- Only a content binding assigns in its effect. -/
theorem effect_vars_kind (E : Env V) (h : Bool) (i : Nat) (p : Page V) (hk : ∀ q, (E.ctl i).kind ≠ .content q) :
    (effectBody E h i p).vars = p.vars ∧ (effectBody E h i p).dirty = p.dirty ∧
      (effectBody E h i p).stale = p.stale ∧ (effectBody E h i p).sets = p.sets := by
  unfold effectBody; dsimp only
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rename_i q hq; exact absurd hq (hk q)
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem effect_dirty_other (E : Env V) (h : Bool) (i : Nat) (p : Page V) (j : Nat)
    (hb : (E.ctl j).var ≠ (E.ctl i).var) : (effectBody E h i p).dirty j = p.dirty j := by
  unfold effectBody; dsimp only
  split
  · split <;> rfl
  · rfl
  · split <;> rfl
  · rfl
  · split
    · rfl
    · rw [setVar_dirty_other _ _ _ _ _ hb]; rfl
    · rfl
  · rfl

/-- After the binding effect of any element, an effect that is not scheduled reads the variable that it read
    before. -/
theorem effect_clean (E : Env V) (h : Bool) (i : Nat) (p : Page V) (j : Nat) (hj : j < E.n)
    (hd : (effectBody E h i p).dirty j = false) :
    p.dirty j = false ∧ (effectBody E h i p).vars (E.ctl j).var = p.vars (E.ctl j).var := by
  by_cases hk : ∀ q, (E.ctl i).kind ≠ .content q
  · obtain ⟨h1, h2, _⟩ := effect_vars_kind E h i p hk
    rw [h2] at hd; rw [h1]; exact ⟨hd, by trivial⟩
  · obtain ⟨q, hq⟩ : ∃ q, (E.ctl i).kind = .content q := by
      cases hk' : (E.ctl i).kind with
      | content q => exact ⟨q, rfl⟩
      | _ => exact absurd (fun q => by rw [hk']; simp) hk
    unfold effectBody at hd ⊢
    simp only [hq] at hd ⊢
    split at hd
    · exact ⟨hd, by trivial⟩
    · exact setVar_clean E _ _ _ j hj hd
    · exact ⟨hd, by trivial⟩

theorem effect_dirty_mono (E : Env V) (h : Bool) (i : Nat) (p : Page V) (j : Nat) (hd : p.dirty j = true) :
    (effectBody E h i p).dirty j = true := by
  unfold effectBody; dsimp only
  split
  · split <;> exact hd
  · exact hd
  · split <;> exact hd
  · exact hd
  · split
    · exact hd
    · exact setVar_dirty_mono _ _ _ _ _ hd
    · exact hd
  · exact hd

/-! ## Induction principles -/

section
variable [DecidableEq V]

/-- **Induction over a flush** (sec-flush): a property that the update of the contents and each scheduled binding
    effect keep, and that a depth error keeps, holds after a flush. The updates run only while a variable has changed,
    and the effects only when the contents are current. -/
theorem flushLoop_inv (E : Env V) (P : Page V → Prop)
    (hU : ∀ p, p.error = none → p.stale = true → P p → P (updateContents E p))
    (hE : ∀ i p, p.error = none → p.stale = false → i < E.n → p.dirty i = true → P p → P (runEffect E false i p))
    (hD : ∀ p x, P p → P { p with error := some x }) :
    ∀ fuel p, P p → P (flushLoop E fuel p) := by
  intro fuel
  induction fuel with
  | zero => intro p hp; unfold flushLoop; split
            · exact hD _ _ hp
            · exact hp
  | succ k ih =>
    intro p hp
    unfold flushLoop
    simp only [memo_eq]
    split
    · exact hp
    · rename_i he
      have he : p.error = none := by simpa using he
      split
      · rename_i hs; exact ih _ (hU p he hs hp)
      · rename_i hs
        split
        · rename_i i hi
          have h1 := List.find?_some hi
          have h2 := List.mem_of_find?_eq_some hi
          exact ih _ (hE i p he (by simpa using hs) (List.mem_range.mp h2) h1 hp)
        · exact hp

/-- **A flush without error is complete** (sec-flush): the contents are current and no binding effect is
    scheduled. -/
theorem flushLoop_done (E : Env V) : ∀ fuel p, (flushLoop E fuel p).error = none →
    (flushLoop E fuel p).stale = false ∧ ∀ i, i < E.n → (flushLoop E fuel p).dirty i = false := by
  intro fuel
  have key : ∀ p : Page V, p.stale = false → firstDirty E p = none →
      p.stale = false ∧ ∀ i, i < E.n → p.dirty i = false := by
    intro p hs hd
    refine ⟨hs, fun i hi => ?_⟩
    have := List.find?_eq_none.mp hd i (List.mem_range.mpr hi)
    simpa using this
  induction fuel with
  | zero =>
    intro p
    unfold flushLoop
    split
    · intro h; simp at h
    · rename_i h; intro he
      rw [he] at h
      simp only [Option.isNone_none, Bool.true_and, Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      exact key p h.1 (by simpa using h.2)
  | succ k ih =>
    intro p
    unfold flushLoop
    simp only [memo_eq]
    split
    · rename_i he; intro h; rw [h] at he; simp at he
    · split
      · exact ih _
      · rename_i hs
        split
        · exact ih _
        · rename_i hd; intro _; exact key p (by simpa using hs) hd

theorem flush_done (E : Env V) (p : Page V) (h : (flush E p).error = none) :
    (flush E p).stale = false ∧ ∀ i, i < E.n → (flush E p).dirty i = false := flushLoop_done E _ p h

/-- An error stays (the page stops). -/
theorem flush_error (E : Env V) (p : Page V) (h : p.error.isSome = true) : flush E p = p := by
  unfold flush flushFuel flushLoop; rw [ite_eq_left h]

theorem flush_error_none (E : Env V) (p : Page V) (h : (flush E p).error = none) : p.error = none := by
  cases he : p.error with
  | none => rfl
  | some x => rw [flush_error E p (by simp [he]), he] at h; cases h

omit [DecidableEq V] in
theorem setup_error (E : Env V) (h : Bool) (i : Nat) (p : Page V) (he : p.error.isSome = true) : setup E h i p = p := by
  unfold setup; rw [ite_eq_left he]

omit [DecidableEq V] in
theorem setups_error_none (E : Env V) (h : Bool) (p : Page V) : ∀ k j, j ≤ k →
    (setups E h p k).error = none → (setups E h p j).error = none := by
  intro k
  induction k with
  | zero => intro j hj he; rw [Nat.le_zero.mp hj]; exact he
  | succ k ih =>
    intro j hj he
    by_cases hjk : j = k + 1
    · subst hjk; exact he
    · apply ih j (by omega)
      cases h2 : (setups E h p k).error with
      | none => rfl
      | some x =>
        have h3 : setups E h p (k + 1) = setups E h p k := by
          show memo _ _ = _; rw [memo_eq, setup_error E h k _ (by simp [h2])]
        rw [h3, h2] at he; cases he

omit [DecidableEq V] in
/-- **Induction over the setups**: a property that every setup keeps holds after them. -/
theorem setups_inv (E : Env V) (h : Bool) (P : Page V → Prop)
    (hS : ∀ i p, i < E.n → p.error = none → P p → P (setup E h i p)) (p : Page V) (hp : P p) :
    ∀ k, k ≤ E.n → P (setups E h p k) := by
  intro k
  induction k with
  | zero => intro _; exact hp
  | succ k ih =>
    intro hk
    show P (memo _ _); rw [memo_eq]
    cases he : (setups E h p k).error with
    | none => exact hS k _ (by omega) he (ih (by omega))
    | some x => rw [setup_error E h k _ (by simp [he])]; exact ih (by omega)

omit [DecidableEq V] in
/-- **Induction over the setups, with the setup of one element**: a property `P` before the setup of `i`, that this setup
    turns into `Q`, which the later ones keep. -/
theorem setups_at (E : Env V) (h : Bool) (P Q : Page V → Prop) (i : Nat) (hi : i < E.n)
    (h1 : ∀ j p, j < E.n → j ≠ i → p.error = none → P p → P (setup E h j p))
    (h2 : ∀ p, p.error = none → P p → Q (setup E h i p))
    (h3 : ∀ j p, j < E.n → j ≠ i → p.error = none → Q p → Q (setup E h j p))
    (p : Page V) (hp : P p) (he : (setups E h p E.n).error = none) : Q (setups E h p E.n) := by
  have hbefore : ∀ k, k ≤ i → P (setups E h p k) := by
    intro k
    induction k with
    | zero => intro _; exact hp
    | succ k ih =>
      intro hk
      show P (memo _ _); rw [memo_eq]
      exact h1 k _ (by omega) (by omega) (setups_error_none E h p E.n k (by omega) he) (ih (by omega))
  have hafter : ∀ d, i + 1 + d ≤ E.n → Q (setups E h p (i + 1 + d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      show Q (memo _ _); rw [memo_eq]
      exact h2 _ (setups_error_none E h p E.n i (by omega) he) (hbefore i (Nat.le_refl _))
    | succ d ih =>
      intro hd
      show Q (memo _ _); rw [memo_eq]
      exact h3 (i + 1 + d) _ (by omega) (by omega) (setups_error_none E h p E.n (i + 1 + d) (by omega) he) (ih (by omega))
  have := hafter (E.n - (i + 1)) (by omega)
  rwa [show i + 1 + (E.n - (i + 1)) = E.n by omega] at this

end

/-- The page after the assignment of a setup and the queued removal, before its effect. -/
def setupPre (E : Env V) (h : Bool) (i : Nat) (p : Page V) : Page V :=
  let p1 := if h && (E.ctl i).removes (p.els i).type then { p with micro := p.micro ++ [.removeDefaults i] } else p
  match setupValue E h i p with
  | some w => setVar E (E.ctl i).var w p1
  | none => p1

theorem setup_eq (E : Env V) (h : Bool) (i : Nat) (p : Page V) (he : p.error = none) :
    setup E h i p = runEffect E h i (setupPre E h i p) := by
  unfold setup setupPre; rw [ite_eq_right (by simp [he])]; rfl

@[simp] theorem setupPre_els (E : Env V) (h : Bool) (i : Nat) (p : Page V) : (setupPre E h i p).els = p.els := by
  unfold setupPre; dsimp only
  split <;> split <;> simp

theorem setupPre_vars_other (E : Env V) (h : Bool) (i : Nat) (p : Page V) (b : Nat) (hb : (E.ctl i).var ≠ b) :
    (setupPre E h i p).vars b = p.vars b := by
  unfold setupPre; dsimp only
  split <;> split <;> first | rfl | rw [setVar_other _ _ _ _ _ (Ne.symm hb)]

theorem setupPre_vars_none (E : Env V) (h : Bool) (i : Nat) (p : Page V) (hs : setupValue E h i p = none) :
    (setupPre E h i p).vars = p.vars ∧ (setupPre E h i p).dirty = p.dirty ∧ (setupPre E h i p).sets = p.sets := by
  unfold setupPre; simp only [hs]; split <;> exact ⟨rfl, rfl, rfl⟩

theorem setupPre_some (E : Env V) (h : Bool) (i : Nat) (p : Page V) (w : V) (hs : setupValue E h i p = some w) :
    ((setupPre E h i p).vars (E.ctl i).var = w ∨ (E.J.strictEq w (p.vars (E.ctl i).var) = true ∧
        (setupPre E h i p).vars (E.ctl i).var = p.vars (E.ctl i).var)) ∧
      (setupPre E h i p).sets = p.sets ++ [((E.ctl i).var, w)] := by
  unfold setupPre; simp only [hs]
  refine ⟨?_, by rw [setVar_sets]; split <;> rfl⟩
  have h' := setVar_vars' E (E.ctl i).var w
    (if h && (E.ctl i).removes (p.els i).type then { p with micro := p.micro ++ [.removeDefaults i] } else p)
  have hv : (if h && (E.ctl i).removes (p.els i).type then { p with micro := p.micro ++ [.removeDefaults i] } else p).vars
      = p.vars := by split <;> rfl
  rw [hv] at h'
  exact h'

theorem setupPre_dirty_other (E : Env V) (h : Bool) (i : Nat) (p : Page V) (j : Nat) (hb : (E.ctl j).var ≠ (E.ctl i).var) :
    (setupPre E h i p).dirty j = p.dirty j := by
  unfold setupPre; dsimp only
  split <;> split <;> first | rfl | rw [setVar_dirty_other _ _ _ _ _ hb]

theorem setupPre_clean (E : Env V) (h : Bool) (i : Nat) (p : Page V) (j : Nat) (hj : j < E.n)
    (hd : (setupPre E h i p).dirty j = false) :
    p.dirty j = false ∧ (setupPre E h i p).vars (E.ctl j).var = p.vars (E.ctl j).var := by
  unfold setupPre at hd ⊢; dsimp only at hd ⊢
  split at hd
  · split at hd
    · rename_i h1; simp only [h1, ite_true]; exact setVar_clean E _ _ _ j hj hd
    · rename_i h1; simp only [h1]; exact setVar_clean E _ _ _ j hj hd
  · split at hd
    · rename_i h1; simp only [h1, ite_true]; exact ⟨hd, by trivial⟩
    · rename_i h1; simp only [h1]; exact ⟨hd, by trivial⟩

theorem setupPre_micro_client (E : Env V) (i : Nat) (p : Page V) : (setupPre E false i p).micro = p.micro := by
  unfold setupPre; dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  split <;> simp

theorem setupPre_error (E : Env V) (h : Bool) (i : Nat) (p : Page V) : (setupPre E h i p).error = p.error := by
  unfold setupPre; dsimp only
  split <;> split <;> simp

theorem setupPre_resync (E : Env V) (h : Bool) (i : Nat) (p : Page V) : (setupPre E h i p).resync = p.resync := by
  unfold setupPre; dsimp only
  split <;> split <;> simp

end SvelteRender.Pkg11Bindings05
