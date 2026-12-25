/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: `bind:value` on inputs and textareas of a page.

  * `value_property`: in every run of a mounted page, the `value` attribute stays as the template gave it, and after
    every flush the value property shows the bound value (bind.value.property).
  * `event_assigns`, `number_event`: what an `input` event assigns (bind.value.number).
  * `setup_default`: the setup with a nullish bound value (bind.value.default-value).
  * `checkbox_effect`, `checkbox_event`, `checkbox_flush` (bind.value.checkbox).
  * `date_effect`, `date_run` (bind.value.date-partial).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.Pkg11Bindings05Frame

namespace SvelteRender.Pkg11Bindings05

open SvelteRender.BindEvents

variable {V : Type}

/-! ## The invariant of an element with bind:value -/

/-- An element whose value property is a state of its own, with the type `T` and the attributes `A`; its value has been
    sanitized; the children of a `textarea` are static. -/
structure Base (H : Host V) (T : String) (A : List (String × String)) (e : El V) : Prop where
  own : e.ownValue = true
  type : e.type = T
  attrs : e.attrs = A
  dom : e.type = "textarea" → ∃ d, e.content = .dom d
  sane : ∀ s, e.value = some s → H.san e.type s = s

theorem Base.checked {H : Host V} {T A} {e : El V} (h : Base H T A e) (c : Option Bool) :
    Base H T A { e with checked := c } := ⟨h.own, h.type, h.attrs, h.dom, h.sane⟩

theorem Base.setVal {J : JsOps V} {H : Host V} (hH : HLaws J H) {T A} {e : El V} (h : Base H T A e) (s : String) :
    Base H T A (e.setVal H s) := by
  have ho := h.own
  refine ⟨by unfold El.ownValue at *; rw [setVal_type]; exact ho, by rw [setVal_type]; exact h.type,
    by rw [setVal_attrs H s e ho]; exact h.attrs, by rw [setVal_type, setVal_content]; exact h.dom, ?_⟩
  intro s' hs'
  unfold El.setVal at hs' ⊢
  rw [ite_eq_left ho] at hs' ⊢
  simp only [Option.some.injEq] at hs'
  subst hs'
  exact hH.san_idem _ _

theorem base_update [DecidableEq V] (J : JsOps V) {H : Host V} {T A} {e : El V} (h : Base H T A e) (fr : Bool) (σ : Store V) :
    Base H T A { e with content := e.content.update J fr σ } :=
  ⟨h.own, h.type, h.attrs, fun ht => by obtain ⟨d, hd⟩ := h.dom ht; exact ⟨d, by simp [hd, Content.update]⟩, h.sane⟩

theorem val_update [DecidableEq V] (J : JsOps V) (H : Host V) (e : El V) (hd : e.type = "textarea" → ∃ d, e.content = .dom d)
    (fr : Bool) (σ : Store V) : ({ e with content := e.content.update J fr σ } : El V).val H = e.val H := by
  unfold El.val El.dflt El.ownValue
  dsimp only
  by_cases ht : e.type = "textarea"
  · obtain ⟨d, hd⟩ := hd ht
    simp [hd, Content.update]; rfl
  · simp [ht]; rfl

/-- The invariant of the element `i` with `bind:value`: while its effect is not scheduled, it shows the bound value. -/
structure Keep (E : Env V) (i : Nat) (T : String) (A : List (String × String)) (p : Page V) : Prop where
  base : Base E.H T A (p.els i)
  shown : p.error = none → p.dirty i = false → Shown E.J E.H (p.vars (E.ctl i).var) (p.els i)

theorem keep_congr {E : Env V} {i : Nat} {T A} {p q : Page V} (h : Keep E i T A p)
    (he : q.els i = p.els i ∨ ∃ d, q.els i = { p.els i with checked := some d })
    (hc : q.error = none → q.dirty i = false → p.error = none ∧ p.dirty i = false ∧
      q.vars (E.ctl i).var = p.vars (E.ctl i).var) : Keep E i T A q := by
  rcases he with he | ⟨d, he⟩
  · refine ⟨by rw [he]; exact h.base, fun h1 h2 => ?_⟩
    obtain ⟨a, b, c⟩ := hc h1 h2
    rw [he, c]; exact h.shown a b
  · refine ⟨by rw [he]; exact h.base.checked _, fun h1 h2 => ?_⟩
    obtain ⟨a, b, c⟩ := hc h1 h2
    rw [he, c]; exact h.shown a b

theorem keep_setVar {E : Env V} {i : Nat} (hi : i < E.n) {T A} {p : Page V} (h : Keep E i T A p) (b : Nat) (v : V) :
    Keep E i T A (setVar E b v p) :=
  keep_congr h (.inl (by simp)) (fun h1 h2 => ⟨by simpa using h1, setVar_clean E b v p i hi h2⟩)

theorem keep_effect {E : Env V} (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n) (hk : (E.ctl i).kind = .value) {T A} (h : Bool)
    (j : Nat) {p : Page V} (hb : Base E.H T A (p.els i)) (hp : j ≠ i → Keep E i T A p) (he : p.error = none) :
    Keep E i T A (runEffect E h j p) := by
  unfold runEffect
  by_cases hj : j = i
  · subst hj
    unfold effectBody; simp only [hk]
    split
    · rename_i e' hv
      refine ⟨?_, fun _ _ => ?_⟩
      · simp only [setEl, upd_same]
        rcases valueEffect_ok hv with ⟨rfl, _⟩ | ⟨s, _, rfl⟩
        · exact hb
        · exact hb.setVal hH s
      · simp only [setEl, upd_same]; exact valueEffect_shown hb.own hv
    · exact ⟨hb, fun h1 => by simp at h1⟩
  · refine keep_congr (hp hj) (effect_other E h j { p with dirty := upd p.dirty j false } i (Ne.symm hj)) (fun _ h2 => ⟨he, ?_⟩)
    have := effect_clean E h j { p with dirty := upd p.dirty j false } i hi h2
    simpa [Ne.symm hj] using this

/-! ## Setups, flush -/

theorem keep_setup {E : Env V} (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n) (hk : (E.ctl i).kind = .value) {T A} (h : Bool)
    (j : Nat) {p : Page V} (hb : Base E.H T A (p.els i)) (hp : j ≠ i → Keep E i T A p) (he : p.error = none) :
    Keep E i T A (setup E h j p) := by
  rw [setup_eq E h j p he]
  refine keep_effect hH hi hk h j (by simpa using hb) (fun hj => ?_) (by rw [setupPre_error]; exact he)
  exact keep_congr (hp hj) (.inl (by simp)) (fun h1 h2 => ⟨he, setupPre_clean E h j p i hi h2⟩)

theorem base_setup {E : Env V} {i : Nat} {T A} (h : Bool) (j : Nat) (hj : j ≠ i) {p : Page V}
    (hb : Base E.H T A (p.els i)) (he : p.error = none) : Base E.H T A ((setup E h j p).els i) := by
  rw [setup_eq E h j p he]
  unfold runEffect
  rcases effect_other E h j { setupPre E h j p with dirty := upd (setupPre E h j p).dirty j false } i (Ne.symm hj) with h' | ⟨d, h'⟩
  · rw [h']; simpa using hb
  · rw [h']; simpa using hb.checked (some d)

section
variable [DecidableEq V]

theorem keep_update {E : Env V} {i : Nat} {T A} {p : Page V} (h : Keep E i T A p) : Keep E i T A (updateContents E p) := by
  unfold updateContents
  refine ⟨?_, fun h1 h2 => ?_⟩
  · dsimp only; split
    · exact base_update E.J h.base _ _
    · exact h.base
  · dsimp only; split
    · have hs := h.shown h1 h2
      have hv := val_update E.J E.H (p.els i) h.base.dom (E.ctl i).frozen p.vars
      unfold Shown at hs ⊢
      rw [hv]; exact hs
    · exact h.shown h1 h2

omit [DecidableEq V] in
theorem keep_error {E : Env V} {i : Nat} {T A} {p : Page V} (h : Keep E i T A p) (x : Err) :
    Keep E i T A { p with error := some x } := ⟨h.base, fun h1 => by simp at h1⟩

theorem keep_flush {E : Env V} (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n) (hk : (E.ctl i).kind = .value) {T A}
    {p : Page V} (h : Keep E i T A p) : Keep E i T A (flush E p) :=
  flushLoop_inv E (Keep E i T A) (fun _ _ _ hp => keep_update hp)
    (fun j _ he _ _ _ hp => keep_effect hH hi hk false j hp.base (fun _ => hp) he) (fun _ x hp => keep_error hp x) _ p h

omit [DecidableEq V] in
theorem keep_setups {E : Env V} (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n) (hk : (E.ctl i).kind = .value) {T A}
    (h : Bool) {p : Page V} (hb : Base E.H T A (p.els i)) :
    Keep E i T A (setups E h p E.n) ∨ (setups E h p E.n).error ≠ none ∧ Base E.H T A ((setups E h p E.n).els i) := by
  by_cases he : (setups E h p E.n).error = none
  · left
    exact setups_at E h (fun q => Base E.H T A (q.els i)) (Keep E i T A) i hi
      (fun j q _ hj he hq => base_setup h j hj hq he)
      (fun q he hq => keep_setup hH hi hk h i hq (fun hc => absurd rfl hc) he)
      (fun j q _ hj he hq => keep_setup hH hi hk h j hq.base (fun _ => hq) he) p hb he
  · right
    refine ⟨he, ?_⟩
    refine setups_inv E h (fun q => Base E.H T A (q.els i)) (fun j q hj he hq => ?_) p hb E.n (Nat.le_refl _)
    by_cases hji : j = i
    · subst hji; exact (keep_setup hH hi hk h j hq (fun hc => absurd rfl hc) he).base
    · exact base_setup h j hji hq he

omit [DecidableEq V] in
/-- After the setups of a page, the element `i` with `bind:value` satisfies its invariant. -/
theorem keep_setups' {E : Env V} (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n) (hk : (E.ctl i).kind = .value) {T A}
    (h : Bool) {p : Page V} (hb : Base E.H T A (p.els i)) : Keep E i T A (setups E h p E.n) := by
  rcases keep_setups hH hi hk h hb with h' | ⟨h1, h2⟩
  · exact h'
  · exact ⟨h2, fun h3 => absurd h3 h1⟩

/-! ## Events and steps -/

omit [DecidableEq V] in
/-- An `input` event of an input that is not a checkbox in development assigns its converted value
    (sec-bindvalue step 2). -/
theorem listener_value (E : Env V) (i : Nat) (p : Page V) (hk : (E.ctl i).kind = .value)
    (hc : (E.dev && (p.els i).type == "checkbox") = false) :
    listener E i p =
      { setVar E (E.ctl i).var ((p.els i).conv E.J ((p.els i).val E.H)) p with
        resync := p.resync ++ [(i, (p.els i).conv E.J ((p.els i).val E.H))] } := by
  unfold listener; simp [hk, hc]

omit [DecidableEq V] in
theorem conv_refl {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) {T A} {e : El V} (hb : Base E.H T A e) :
    E.J.strictEq (e.conv E.J (e.val E.H)) (e.conv E.J (e.val E.H)) = true := by
  unfold El.conv
  split
  · rename_i hn
    rw [← val_dflt_san E.J E.H hH e hb.sane hb.own]
    exact hH.num_self _ _ ((numLike_iff e).mp hn)
  · rw [strict_str _ hJ]; simp

omit [DecidableEq V] in
theorem own_not_checkbox {e : El V} (h : e.ownValue = true) : e.type ≠ "checkbox" ∧ e.type ≠ "radio" := by
  unfold El.ownValue reflectingTypes at h
  constructor <;> intro hc <;> rw [hc] at h <;> simp at h

omit [DecidableEq V] in
/-- The listener of the element `i` establishes the invariant, whatever the user did to the value before. -/
theorem keep_listener_self {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) {i : Nat}
    (hk : (E.ctl i).kind = .value) {T A} {p : Page V} (hb : Base E.H T A (p.els i)) : Keep E i T A (listener E i p) := by
  rw [listener_value E i p hk (by simp [(own_not_checkbox hb.own).1])]
  refine ⟨by simpa using hb, fun _ _ => ?_⟩
  simp only [setVar_els]
  apply conv_shown
  rcases setVar_vars E (E.ctl i).var ((p.els i).conv E.J ((p.els i).val E.H)) p with h | h
  · rw [h]; exact conv_refl hJ hH hb
  · rw [strict_symm _ hJ]; exact h

omit [DecidableEq V] in
theorem keep_listener_other {E : Env V} {i : Nat} (hi : i < E.n) {T A} {p : Page V} (h : Keep E i T A p) (j : Nat) :
    Keep E i T A (listener E j p) := by
  unfold listener; dsimp only
  split
  · split
    · exact ⟨h.base, h.shown⟩
    · have := keep_setVar hi h (E.ctl j).var ((p.els j).conv E.J ((p.els j).val E.H))
      exact ⟨this.base, this.shown⟩
  · exact keep_setVar hi h _ _
  · exact keep_setVar hi h _ _
  · split <;> exact keep_setVar hi h _ _
  · exact keep_setVar hi h _ _
  · exact h

omit [DecidableEq V] in
theorem keep_edit_other {E : Env V} {i : Nat} {T A} {p : Page V} (h : Keep E i T A p) (j : Nat) (hj : j ≠ i) (x : Edit V) :
    Keep E i T A (edit E.H j p x) := by
  have key : ∀ e, Keep E i T A (setEl j e p) := fun e =>
    keep_congr h (.inl (by simp [setEl, Ne.symm hj])) (fun h1 h2 => ⟨h1, h2, rfl⟩)
  cases x with
  | checked c => exact keep_congr h (setChecked_form j c p i) (fun h1 h2 => ⟨h1, h2, rfl⟩)
  | _ => exact key _

omit [DecidableEq V] in
/-- An edit of the element itself that does not change its type. -/
theorem base_edit {E : Env V} (hH : HLaws E.J E.H) {i : Nat} {T A} {p : Page V} (hb : Base E.H T A (p.els i)) (x : Edit V)
    (hx : ∀ t, x ≠ .type t) : Base E.H T A ((edit E.H i p x).els i) := by
  cases x with
  | value s =>
    simp only [edit, setEl, upd_same]
    rw [ite_eq_left hb.own]
    exact ⟨hb.own, hb.type, hb.attrs, hb.dom, fun s' h => by
      simp only [Option.some.injEq] at h; subst h; exact hH.san_idem _ _⟩
  | partialDate s =>
    simp only [edit, setEl, upd_same]
    exact ⟨hb.own, hb.type, hb.attrs, hb.dom, fun s' h => by
      simp only [Option.some.injEq] at h; subst h; exact hH.san_idem _ _⟩
  | checked c => simp only [edit]; rw [setChecked_self]; exact hb.checked _
  | files f => simp only [edit, setEl, upd_same]; exact ⟨hb.own, hb.type, hb.attrs, hb.dom, hb.sane⟩
  | content d => simp only [edit, setEl, upd_same]; exact ⟨hb.own, hb.type, hb.attrs, fun _ => ⟨d, rfl⟩, hb.sane⟩
  | type t => exact absurd rfl (hx t)

/-- The steps of a run that do not change the type of the element `i`, and in which every change of it by the user is
    followed by its event. -/
def Allowed (i : Nat) : Step V → Prop
  | .user j (.type _) => j ≠ i
  | .silent j _ => j ≠ i
  | _ => True

omit [DecidableEq V] in
/-- A resynchronisation keeps the invariant (sec-bindvalue step 1). -/
theorem keep_resync {E : Env V} (hH : HLaws E.J E.H) {i : Nat} {T A} {p : Page V} (h : Keep E i T A p)
    (r : Nat × V) : Keep E i T A (runResync E r p) := by
  unfold runResync; dsimp only
  split
  · exact h
  · split
    · rename_i s hs
      by_cases hr : r.1 = i
      · subst hr
        refine ⟨by simp only [setEl, upd_same]; exact h.base.setVal hH s, fun _ _ => ?_⟩
        simp only [setEl, upd_same]
        exact .inl ⟨s, hs, by rw [setVal_val E.H s _ h.base.own, setVal_type]⟩
      · exact keep_congr h (.inl (by simp [setEl, Ne.symm hr])) (fun h1 h2 => ⟨h1, h2, rfl⟩)
    · exact ⟨h.base, h.shown⟩

theorem keep_tick {E : Env V} (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n) (hk : (E.ctl i).kind = .value) {T A}
    {p : Page V} (h : Keep E i T A p) (hm : p.micro = []) : Keep E i T A (tick E p) := by
  have hd : drain E p = p := by unfold drain; split <;> simp [hm]; cases p; simp_all
  have hf := keep_flush hH hi hk h
  unfold tick
  simp only [hd, memo_eq]
  split
  · exact hf
  · have : ∀ (l : List (Nat × V)) (q : Page V), Keep E i T A q → Keep E i T A (l.foldl (fun q r => runResync E r q) q) := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons r l ih => exact fun q hq => ih _ (keep_resync hH hq r)
    exact this _ _ ⟨hf.base, hf.shown⟩

/-! ## No microtask outside hydration -/

theorem flush_micro (E : Env V) (p : Page V) (m : List Micro) (h : p.micro = m) : (flush E p).micro = m :=
  flushLoop_inv E (fun q => q.micro = m) (fun _ _ _ hp => hp)
    (fun j q _ _ _ _ hp => by unfold runEffect; rw [effect_micro]; exact hp) (fun _ _ hp => hp) _ p h

theorem step_micro (E : Env V) (p : Page V) (s : Step V) (h : p.micro = []) : (step E p s).micro = [] := by
  have hl : ∀ i (q : Page V), (listener E i q).micro = q.micro := by
    intro i q; unfold listener; dsimp only
    split
    · split <;> simp
    · simp
    · simp
    · split <;> simp
    · simp
    · rfl
  have he : ∀ i (q : Page V) x, (edit E.H i q x).micro = q.micro := by intro i q x; cases x <;> rfl
  unfold step; rw [memo_eq]
  cases s with
  | assign b v => dsimp only; split
                  · exact h
                  · unfold assignVar; simpa using h
  | user i x => dsimp only; split
                · exact h
                · rw [hl, he]; exact h
  | silent i x => dsimp only; split
                  · exact h
                  · rw [he]; exact h
  | flush => exact flush_micro E p [] h
  | tick =>
    have hd : drain E p = p := by unfold drain; split <;> simp [h]; cases p; simp_all
    unfold tick
    simp only [hd, memo_eq]
    split
    · exact flush_micro E p [] h
    · have : ∀ (l : List (Nat × V)) (q : Page V), q.micro = [] → (l.foldl (fun q r => runResync E r q) q).micro = [] := by
        intro l
        induction l with
        | nil => exact fun _ h => h
        | cons r l ih =>
          intro q hq; apply ih; unfold runResync; dsimp only
          split
          · exact hq
          · split <;> exact hq
      exact this _ _ (flush_micro E p [] h)

theorem mount_micro (E : Env V) (p : Page V) (h : p.micro = []) : (mount E false p).micro = [] := by
  refine flush_micro E _ [] ?_
  refine setups_inv E false (fun q => q.micro = []) (fun i q _ he hq => ?_) p h E.n (Nat.le_refl _)
  rw [setup_eq E false i q he]; unfold runEffect; rw [effect_micro]
  show (setupPre E false i q).micro = []
  rw [setupPre_micro_client]; exact hq

theorem keep_step {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .value) {T A} {p : Page V} (h : Keep E i T A p) (hm : p.micro = []) (s : Step V)
    (hs : Allowed i s) : Keep E i T A (step E p s) := by
  unfold step; rw [memo_eq]
  cases s with
  | assign b v =>
    dsimp only; split
    · exact h
    · have := keep_setVar hi h b v
      exact ⟨this.base, this.shown⟩
  | user j x =>
    dsimp only; split
    · exact h
    · by_cases hj : j = i
      · subst hj
        refine keep_listener_self hJ hH hk (base_edit hH h.base x ?_)
        rintro t rfl; exact hs rfl
      · exact keep_listener_other hi (keep_edit_other h j hj x) j
  | silent j x =>
    dsimp only; split
    · exact h
    · exact keep_edit_other h j hs x
  | flush => exact keep_flush hH hi hk h
  | tick => exact keep_tick hH hi hk h hm

theorem run_micro (E : Env V) : ∀ (l : List (Step V)) (p : Page V), p.micro = [] → (run E p l).micro = []
  | [], _, h => h
  | s :: l, p, h => run_micro E l _ (step_micro E p s h)

theorem keep_run {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .value) {T A} : ∀ (l : List (Step V)) (p : Page V), Keep E i T A p → p.micro = [] →
    (∀ s ∈ l, Allowed i s) → Keep E i T A (run E p l)
  | [], _, h, _, _ => h
  | s :: l, p, h, hm, hs =>
    keep_run hJ hH hi hk l _ (keep_step hJ hH hi hk h hm s (hs s (by simp))) (step_micro E p s hm)
      (fun s' h' => hs s' (by simp [h']))

/-! ## bind.value.property -/

/-- **The binding writes the property and not the attribute** (bind.value.property, bind.value.textarea). In a mounted
    page with any other elements and bindings, let `i` have `bind:value` and a type whose value property is a state
    of its own (HTML: every input but checkboxes, radio buttons, hidden inputs and buttons; a `textarea`). After the
    mount and any steps of the program and the user, its content attributes are those of the template. And after
    every flush without error its value property shows the bound value (`Shown`). -/
theorem value_property {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .value) (p : Page V) (hm : p.micro = [])
    (hb : Base E.H (p.els i).type (p.els i).attrs (p.els i)) (l : List (Step V)) (hl : ∀ s ∈ l, Allowed i s) :
    let q := run E (mount E false p) l
    (q.els i).attrs = (p.els i).attrs ∧
      ((flush E q).els i).attrs = (p.els i).attrs ∧
      ((flush E q).error = none → Shown E.J E.H ((flush E q).vars (E.ctl i).var) ((flush E q).els i)) := by
  intro q
  have hq : Keep E i (p.els i).type (p.els i).attrs q :=
    keep_run hJ hH hi hk l _ (keep_flush hH hi hk (keep_setups' hH hi hk false hb)) (mount_micro E p hm) hl
  have hf := keep_flush hH hi hk hq
  exact ⟨hq.base.attrs, hf.base.attrs, fun he => hf.shown he ((flush_done E q he).2 i hi)⟩

omit [DecidableEq V] in
/-- What `Shown` says for a String bound to an input that is neither number-like nor a date: the value property is the
    sanitized String. -/
theorem shown_string {J : JsOps V} (hJ : JLaws J) {H : Host V} (hH : HLaws J H) {T A} {e : El V} (hb : Base H T A e) (s : String)
    (hn : e.numLike = false) (hd : e.type ≠ "date") (h : Shown J H (J.str s) e) : e.val H = H.san e.type s := by
  rcases h with ⟨s', hs', h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h
  · unfold outText at hs'; rw [nullish_str J hJ, hJ.textOf_str] at hs'; simp at hs'; rw [h, hs']
  · rw [hn] at h; cases h
  · exact absurd h hd
  · rw [strict_str J hJ] at h
    simp only [beq_iff_eq] at h
    rw [h]; exact (val_dflt_san J H hH e hb.sane hb.own).symm

/-! ## bind.value.number -/

omit [DecidableEq V] in
/-- **An event assigns the converted value** (bind.value.number, bind.value.input-event): when the user types `s` in the
    input `i`, one [[Set]] of its variable is called, with ToBoundNumber of the sanitized value for a number-like input
    and with that String otherwise; the variable then has this value (or one strictly equal to it that it had). -/
theorem event_assigns (E : Env V) (i : Nat) (hk : (E.ctl i).kind = .value) (p : Page V) (s : String)
    (ho : (p.els i).ownValue = true) :
    let w := (p.els i).conv E.J (E.H.san (p.els i).type s)
    let q := listener E i (edit E.H i p (.value s))
    q.sets = p.sets ++ [((E.ctl i).var, w)] ∧
      (q.vars (E.ctl i).var = w ∨ E.J.strictEq w (q.vars (E.ctl i).var) = true) := by
  intro w q
  have he : (edit E.H i p (.value s)).els i =
      { p.els i with value := some (E.H.san (p.els i).type s), entry := "" } := by
    simp only [edit, setEl, upd_same]; rw [ite_eq_left ho]
  have hv : ((edit E.H i p (.value s)).els i).val E.H = E.H.san (p.els i).type s := by
    rw [he]; unfold El.val
    have : ({ p.els i with value := some (E.H.san (p.els i).type s), entry := "" } : El V).ownValue = true := ho
    rw [ite_eq_left this]; rfl
  have hw : ((edit E.H i p (.value s)).els i).conv E.J (((edit E.H i p (.value s)).els i).val E.H) = w := by
    rw [hv, he]; rfl
  have hq : q = _ := listener_value E i (edit E.H i p (.value s)) hk (by rw [he]; simp [(own_not_checkbox ho).1])
  rw [hw] at hq
  rw [hq]
  refine ⟨by simp [edit, setEl], ?_⟩
  exact setVar_vars E (E.ctl i).var w (edit E.H i p (.value s))

omit [DecidableEq V] in
/-- **Number-like inputs assign a number or null** (bind.value.number): for an input of the type `number` or `range`, the
    value assigned after the user typed `s` is null if the value property is the empty String, and ToNumber of the value
    property otherwise. -/
theorem number_event (E : Env V) (i : Nat) (hk : (E.ctl i).kind = .value) (p : Page V) (s : String)
    (ht : (p.els i).type = "number" ∨ (p.els i).type = "range") :
    (listener E i (edit E.H i p (.value s))).sets = p.sets ++ [((E.ctl i).var,
      if E.H.san (p.els i).type s = "" then E.J.null else E.J.toNumber (E.H.san (p.els i).type s))] := by
  have ho : (p.els i).ownValue = true := by
    unfold El.ownValue reflectingTypes; rcases ht with h | h <;> simp [h]
  have := (event_assigns E i hk p s ho).1
  rw [this]
  simp only [El.conv, (numLike_iff (p.els i)).mpr ht, ite_true, toBound]

omit [DecidableEq V] in
/-- **Every event of a number-like input** (bind.value.number): whatever happened to the input before, an `input` event
    assigns ToNumber of its value property, or null for the empty String. -/
theorem number_any_event (E : Env V) (i : Nat) (hk : (E.ctl i).kind = .value) (p : Page V)
    (ht : (p.els i).type = "number" ∨ (p.els i).type = "range") :
    (listener E i p).sets = p.sets ++ [((E.ctl i).var,
      if (p.els i).val E.H = "" then E.J.null else E.J.toNumber ((p.els i).val E.H))] := by
  rw [listener_value E i p hk (by rcases ht with h | h <;> simp [h])]
  simp only [setVar_sets, El.conv, (numLike_iff (p.els i)).mpr ht, ite_true, toBound]

/-! ## bind.value.default-value -/

omit [DecidableEq V] in
theorem conv_not_nullish {E : Env V} (hJ : JLaws E.J) (e : El V) (hv : e.val E.H ≠ "") :
    E.J.nullish (e.conv E.J (e.val E.H)) = false := by
  unfold El.conv toBound
  by_cases hn : e.numLike = true
  · rw [ite_eq_left hn, ite_eq_right hv]; exact hJ.toNumber_nullish _
  · rw [ite_eq_right hn]; exact nullish_str _ hJ _

omit [DecidableEq V] in
/-- **A nullish bound value takes the value of the input** (bind.value.default-value, bind.value.textarea,
    bind.hydrate.textarea-children). On a client mount and in hydration, in any page, let `i` have `bind:value`, let its
    variable be undefined or null when the binding is set up, and let its value property not be the empty String, for
    example because of a `defaultValue` attribute, the children of a `textarea`, or the default of a range input. Then the
    setup calls [[Set]] once, with the value converted as for an `input` event, the variable has that value
    afterwards, and the element is unchanged. -/
theorem setup_default {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) (h : Bool) (i : Nat)
    (hk : (E.ctl i).kind = .value) (p : Page V) (he : p.error = none) {T A} (hb : Base E.H T A (p.els i))
    (hn : E.J.nullish (p.vars (E.ctl i).var) = true) (hv : (p.els i).val E.H ≠ "") :
    let q := setup E h i p
    let w := (p.els i).conv E.J ((p.els i).val E.H)
    q.vars (E.ctl i).var = w ∧ q.sets = p.sets ++ [((E.ctl i).var, w)] ∧ q.els i = p.els i ∧ q.error = none := by
  intro q w
  have hs : setupValue E h i p = some w := by
    simp [setupValue, hk, valueSetup, hn, hv, w]
  have hpre := setupPre_some E h i p w hs
  -- the variable had a nullish value, which is not strictly equal to the new one
  have hvar : (setupPre E h i p).vars (E.ctl i).var = w := by
    have hne : E.J.strictEq w (p.vars (E.ctl i).var) = false := by
      cases hc : E.J.strictEq w (p.vars (E.ctl i).var) with
      | false => rfl
      | true => have := hJ.cong_nullish _ _ hc; rw [conv_not_nullish hJ _ hv, hn] at this; cases this
    rcases hpre.1 with h' | ⟨h', _⟩
    · exact h'
    · rw [hne] at h'; cases h'
  have heff : valueEffect E.J E.H E.dev w (p.els i) = .ok (p.els i) := by
    have hc := (own_not_checkbox hb.own).1
    have hr := conv_refl hJ hH hb
    unfold valueEffect
    rw [ite_eq_right (by simp [hc])]
    by_cases hnl : (p.els i).numLike = true
    · rw [ite_eq_left]
      have : w = toBound E.J ((p.els i).val E.H) := by simp [w, El.conv, hnl]
      rw [← this]; simp only [hnl, Bool.true_and]; exact hr
    · rw [ite_eq_right (by simp [hnl])]
      have : w = E.J.str ((p.els i).val E.H) := by simp [w, El.conv, hnl]
      rw [ite_eq_right (by simp [hv])]
      rw [ite_eq_left]; rw [← this]; exact hr
  have hq : q = setEl i (p.els i) { setupPre E h i p with dirty := upd (setupPre E h i p).dirty i false } := by
    show setup E h i p = _
    rw [setup_eq E h i p he]
    unfold runEffect effectBody
    simp only [hk, setupPre_els, hvar, heff]
  rw [hq]
  refine ⟨by simpa [setEl] using hvar, by simpa [setEl] using hpre.2, by simp [setEl], ?_⟩
  simp only [setEl]; rw [setupPre_error]; exact he

/-! ## bind.value.checkbox -/

omit [DecidableEq V] in
/-- **The binding effect on a checkbox** (bind.value.checkbox): the binding effect of `bind:value` throws
    `bind_invalid_checkbox_value` exactly when the component was compiled in development mode and the type property of
    the input is `checkbox`. -/
theorem checkbox_effect (J : JsOps V) (H : Host V) (dev : Bool) (v : V) (e : El V) :
    valueEffect J H dev v e = .error .checkbox ↔ dev = true ∧ e.type = "checkbox" := by
  unfold valueEffect
  constructor
  · intro h
    split at h
    · rename_i hc; simpa using hc
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
  · rintro ⟨h1, h2⟩; simp [h1, h2]

omit [DecidableEq V] in
/-- **An input event on a checkbox** (bind.value.checkbox): the listener of `bind:value` throws the error exactly when the
    component was compiled in development mode and the type property is `checkbox`; it then assigns nothing. -/
theorem checkbox_event (E : Env V) (i : Nat) (p : Page V) (hk : (E.ctl i).kind = .value) :
    (listener E i p).rejected = p.rejected ++ (if E.dev = true ∧ (p.els i).type = "checkbox" then [.checkbox] else []) ∧
      ((E.dev = true ∧ (p.els i).type = "checkbox") →
        (listener E i p).vars = p.vars ∧ (listener E i p).sets = p.sets) := by
  by_cases hc : E.dev = true ∧ (p.els i).type = "checkbox"
  · unfold listener; simp [hk, hc.1, hc.2]
  · rw [listener_value E i p hk (by simpa using hc)]
    refine ⟨by simp [hc], fun h => absurd h hc⟩

omit [DecidableEq V] in
/-- The setup of `bind:value` on a checkbox throws in development mode, on a client mount and in hydration
    (bind.value.checkbox). -/
theorem checkbox_setup (E : Env V) (h : Bool) (i : Nat) (p : Page V) (he : p.error = none) (hk : (E.ctl i).kind = .value)
    (hd : E.dev = true) (ht : (p.els i).type = "checkbox") : (setup E h i p).error = some .checkbox := by
  rw [setup_eq E h i p he]
  unfold runEffect effectBody
  simp only [hk, setupPre_els]
  rw [(checkbox_effect E.J E.H E.dev _ (p.els i)).mpr ⟨hd, ht⟩]

/-- **A flush that runs the binding effect of a checkbox throws** (bind.value.checkbox): in development mode, in any page, if
    the effect of `bind:value` on an input whose type is now `checkbox` is scheduled, the flush ends with an error; and
    if it is the only effect scheduled, with `bind_invalid_checkbox_value`. -/
theorem checkbox_flush (E : Env V) (i : Nat) (hi : i < E.n) (p : Page V) (hk : (E.ctl i).kind = .value) (hd : E.dev = true)
    (ht : (p.els i).type = "checkbox") (hs : p.dirty i = true) (he : p.error = none) :
    (flush E p).error ≠ none ∧ ((∀ j, j ≠ i → p.dirty j = false) → (flush E p).error = some .checkbox) := by
  constructor
  · intro hn
    have hinv : (flush E p).error = none → (flush E p).dirty i = true ∧ ((flush E p).els i).type = "checkbox" := by
      refine flushLoop_inv E (fun q : Page V => q.error = none → q.dirty i = true ∧ (q.els i).type = "checkbox")
        (fun q _ _ hq h => ?_) (fun j q hqe _ _ _ hq h => ?_) (fun _ _ _ h => by simp at h) _ p (fun _ => ⟨hs, ht⟩)
      · obtain ⟨a, b⟩ := hq h
        refine ⟨a, ?_⟩
        unfold updateContents; dsimp only; split <;> exact b
      · obtain ⟨a, b⟩ := hq hqe
        unfold runEffect at h ⊢
        by_cases hj : j = i
        · subst hj
          exfalso
          unfold effectBody at h
          simp only [hk] at h
          rw [(checkbox_effect E.J E.H E.dev _ (q.els j)).mpr ⟨hd, b⟩] at h
          simp at h
        · refine ⟨effect_dirty_mono E false j _ i ?_, by rw [effect_type]; exact b⟩
          show upd q.dirty j false i = true
          rw [upd_other _ _ _ _ (Ne.symm hj)]; exact a
    have := (flush_done E p hn).2 i hi
    rw [(hinv hn).1] at this; cases this
  · intro ho
    have hfirst : ∀ q : Page V, q.dirty = p.dirty → firstDirty E q = some i := by
      intro q hq
      unfold firstDirty
      rw [hq]
      cases hf : (List.range E.n).find? p.dirty with
      | none => have := List.find?_eq_none.mp hf i (List.mem_range.mpr hi); exact absurd hs this
      | some j =>
        have hj := List.find?_some hf
        by_cases hji : j = i
        · rw [hji]
        · rw [ho j hji] at hj; cases hj
    have hrun : ∀ k (q : Page V), q.dirty = p.dirty → q.error = none → q.stale = false → (q.els i).type = "checkbox" →
        (flushLoop E (k + 2) q).error = some .checkbox := by
      intro k q hq hqe hqs hqt
      unfold flushLoop
      rw [ite_eq_right (by simp [hqe]), ite_eq_right (by simp [hqs])]
      simp only [hfirst q hq, memo_eq]
      have h1 : (runEffect E false i q).error = some .checkbox := by
        unfold runEffect effectBody
        simp only [hk]
        rw [(checkbox_effect E.J E.H E.dev _ (q.els i)).mpr ⟨hd, hqt⟩]
      unfold flushLoop
      rw [ite_eq_left (by simp [h1])]; exact h1
    unfold flush
    show (flushLoop E (998 + 2) p).error = _
    by_cases hst : p.stale = true
    · unfold flushLoop
      rw [ite_eq_right (by simp [he]), ite_eq_left hst]
      simp only [memo_eq]
      refine hrun 997 (updateContents E p) rfl he rfl ?_
      unfold updateContents; dsimp only; split <;> exact ht
    · exact hrun 998 p rfl he (by simpa using hst) ht

/-! ## bind.value.date-partial -/

omit [DecidableEq V] in
/-- **An empty date is not written for a falsy value** (bind.value.date-partial): if the type property is `date`, the bound
    value is falsy and the value property is the empty String, the binding effect leaves the whole element as it is: the
    value property is not set (`writes`), and what the user has typed of the date stays (`entry`). A write would drop it
    (`setVal_entry`). -/
theorem date_effect (J : JsOps V) (H : Host V) (dev : Bool) (v : V) (e : El V) (ht : e.type = "date")
    (hv : J.toBool v = false) (hs : e.val H = "") : valueEffect J H dev v e = .ok e := by
  unfold valueEffect
  simp [ht, hv, hs, El.numLike]

omit [DecidableEq V] in
/-- A write of the value property drops what the user typed of an incomplete date and is recorded (HTML). -/
theorem setVal_entry (H : Host V) (s : String) (e : El V) (ho : e.ownValue = true) :
    (e.setVal H s).entry = "" ∧ (e.setVal H s).writes = e.writes ++ [s] := by
  unfold El.setVal; rw [ite_eq_left ho]; exact ⟨rfl, rfl⟩

/-- The steps of a program that assign only falsy values to the variable `b`: the user does nothing. -/
def Falsy (J : JsOps V) (b : Nat) : Step V → Prop
  | .assign b' v => b' = b → J.toBool v = false
  | .user _ _ => False
  | .silent _ _ => False
  | _ => True

/-- The state in which a date is partially typed: the element is `e`, the bound value is falsy, and no
    resynchronisation of the element is pending. -/
structure PartialDate (E : Env V) (i : Nat) (e : El V) (p : Page V) : Prop where
  el : p.els i = e
  falsy : E.J.toBool (p.vars (E.ctl i).var) = false
  micro : p.micro = []
  quiet : ∀ r ∈ p.resync, r.1 ≠ i

theorem partial_flush {E : Env V} {i : Nat} (hk : (E.ctl i).kind = .value)
    (hsole : ∀ j, j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) {e : El V} (ht : e.type = "date") (hs : e.val E.H = "")
    (hu : ∀ σ, e.content.update E.J (E.ctl i).frozen σ = e.content) {p : Page V} (h : PartialDate E i e p) :
    PartialDate E i e (flush E p) := by
  refine flushLoop_inv E (PartialDate E i e) (fun q _ _ hq => ?_) (fun j q _ _ _ _ hq => ?_) (fun q x hq => ⟨hq.el, hq.falsy, hq.micro, hq.quiet⟩) _ p h
  · refine ⟨?_, hq.falsy, hq.micro, hq.quiet⟩
    unfold updateContents; dsimp only
    split
    · rw [hq.el, hu]
    · exact hq.el
  · unfold runEffect
    by_cases hj : j = i
    · subst hj
      unfold effectBody
      simp only [hk]
      rw [hq.el, date_effect E.J E.H E.dev _ e ht hq.falsy hs]
      exact ⟨by simp [setEl], hq.falsy, hq.micro, hq.quiet⟩
    · refine ⟨?_, ?_, by rw [effect_micro]; exact hq.micro, by rw [effect_resync]; exact hq.quiet⟩
      · rw [effect_other_eq E false j _ i (Ne.symm hj) (by show (q.els i).type ≠ _; rw [hq.el, ht]; decide)]; exact hq.el
      · rw [effect_vars_other E false j _ _ (hsole j hj)]; exact hq.falsy

/-- **A partially typed date stays while the program assigns falsy values** (bind.value.date-partial). In any page, let `i`
    be a date input with `bind:value` whose value property is the empty String, bound to a variable that no other
    element binds, whose value is falsy. After any assignments (to its variable only of falsy values), flushes and ticks,
    the element is exactly as it was: nothing has written its value property, and what the user has typed is still
    there. -/
theorem date_run {E : Env V} {i : Nat} (hk : (E.ctl i).kind = .value)
    (hsole : ∀ j, j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (hJ : JLaws E.J) (p : Page V) (ht : (p.els i).type = "date")
    (hs : (p.els i).val E.H = "") (hu : ∀ σ, (p.els i).content.update E.J (E.ctl i).frozen σ = (p.els i).content)
    (hf : E.J.toBool (p.vars (E.ctl i).var) = false) (hm : p.micro = []) (hr : ∀ r ∈ p.resync, r.1 ≠ i)
    (l : List (Step V)) (hl : ∀ s ∈ l, Falsy E.J (E.ctl i).var s) : (run E p l).els i = p.els i := by
  suffices h : ∀ (l : List (Step V)) (q : Page V), PartialDate E i (p.els i) q → (∀ s ∈ l, Falsy E.J (E.ctl i).var s) →
      PartialDate E i (p.els i) (run E q l) from (h l p ⟨rfl, hf, hm, hr⟩ hl).el
  intro l
  induction l with
  | nil => exact fun _ h _ => h
  | cons s l ih =>
    intro q hq hl
    refine ih _ ?_ (fun s' h' => hl s' (by simp [h']))
    have hs1 := hl s (by simp)
    unfold step; rw [memo_eq]
    cases s with
    | user j x => exact absurd hs1 (by simp [Falsy])
    | silent j x => exact absurd hs1 (by simp [Falsy])
    | assign b v =>
      dsimp only; split
      · exact hq
      · unfold assignVar
        refine ⟨by simpa using hq.el, ?_, by simpa using hq.micro, by simpa using hq.quiet⟩
        show E.J.toBool ((setVar E b v q).vars _) = false
        by_cases hb : b = (E.ctl i).var
        · subst hb
          rcases setVar_vars E (E.ctl i).var v q with h | h
          · rw [h]; exact hs1 rfl
          · rw [← hJ.cong_toBool _ _ h]; exact hs1 rfl
        · rw [setVar_other _ _ _ _ _ (Ne.symm hb)]; exact hq.falsy
    | flush => exact partial_flush hk hsole ht hs hu hq
    | tick =>
      have hd : drain E q = q := by
        have := hq.micro
        unfold drain; split <;> simp [this]; cases q; simp_all
      have hf := partial_flush hk hsole ht hs hu hq
      unfold tick
      simp only [hd, memo_eq]
      split
      · exact hf
      · have : ∀ (l : List (Nat × V)) (q : Page V), (∀ r ∈ l, r.1 ≠ i) → PartialDate E i (p.els i) q →
            PartialDate E i (p.els i) (l.foldl (fun q r => runResync E r q) q) := by
          intro l
          induction l with
          | nil => exact fun _ _ h => h
          | cons r l ih =>
            intro q hl hq
            refine ih _ (fun r' h' => hl r' (by simp [h'])) ?_
            have hri := hl r (by simp)
            unfold runResync; dsimp only
            split
            · exact hq
            · split
              · exact ⟨by simp only [setEl]; rw [upd_other _ _ _ _ (Ne.symm hri)]; exact hq.el, hq.falsy, hq.micro, hq.quiet⟩
              · exact ⟨hq.el, hq.falsy, hq.micro, hq.quiet⟩
        exact this _ _ hf.quiet ⟨hf.el, hf.falsy, hf.micro, by simp⟩

end

end SvelteRender.Pkg11Bindings05
