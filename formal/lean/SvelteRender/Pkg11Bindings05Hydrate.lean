/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: hydration of `bind:value`, `bind:checked` and `bind:files`,
  and the removal of the `value` and `checked` attributes.

  * `sole_mount`: an element whose variable no other element binds has, after the mount or the hydration of the whole
    page and a tick, the state that its own setup gave it (with the attributes removed in hydration).
  * `hydrate_value`, `hydrate_checked` (bind.hydrate.user-input), `hydrate_files` (bind.hydrate.files),
    `mount_nullish`, `hydrate_textarea` (bind.hydrate.textarea-children, bind.value.textarea).
  * `strip_spec`, `drain_removes`, `hydrate_removes`, `strip_server` (bind.hydrate.remove-defaults).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.Pkg11Bindings05Value

namespace SvelteRender.Pkg11Bindings05

open SvelteRender.BindEvents

variable {V : Type}

/-! ## The removal of the attributes -/

/-- The element after its default attributes have been removed (bind.hydrate.remove-defaults), as `runMicro` does it. -/
def strip (H : Host V) (e : El V) : El V :=
  let e1 := removeValueAttr H e
  if (e1.attr "checked").isSome then
    { e1 with attrs := removeAttr "checked" e1.attrs, checked := some e1.checkedness } else e1

theorem attr_removeAttr (e : El V) (n m : String) (as : List (String × String)) (he : e.attrs = removeAttr n as) :
    e.attr m = if m = n then none else (as.find? (·.1 == m)).map (·.2) := by
  unfold El.attr; rw [he]; unfold removeAttr
  rw [List.find?_filter]
  split
  · rename_i h; subst h
    rw [Option.map_eq_none_iff, List.find?_eq_none]; intro x _; simp
  · rename_i h
    congr 1
    congr 1
    funext a
    by_cases ha : a.1 = m
    · subst ha; simp [h]
    · simp [ha]

theorem find_setAttr (n m s : String) (as : List (String × String)) :
    ((setAttr n s as).find? (·.1 == m)).map (·.2) = if m = n then some s else (as.find? (·.1 == m)).map (·.2) := by
  unfold setAttr
  split
  · rename_i hany
    induction as with
    | nil => simp at hany
    | cons a as ih =>
      simp only [List.map_cons, List.find?_cons]
      by_cases han : a.1 = n
      · subst han
        by_cases hm : m = a.1
        · subst hm; simp
        · simp only [beq_self_eq_true, ite_true]
          have h1 : (a.1 == m) = false := by simp [Ne.symm hm]
          simp only [h1, hm, ite_false]
          by_cases hany' : as.any (·.1 == a.1) = true
          · have := ih hany'; simpa [hm] using this
          · have : as.map (fun x => if x.1 == a.1 then (a.1, s) else x) = as := by
              conv => rhs; rw [← List.map_id as]
              apply List.map_congr_left
              intro x hx
              have : ¬ (x.1 == a.1) = true := fun h => hany' (List.any_eq_true.mpr ⟨x, hx, h⟩)
              simp [this]
            rw [this]
      · have h1 : (a.1 == n) = false := by simp [han]
        simp only [h1, Bool.false_eq_true, ite_false]
        have hany' : as.any (·.1 == n) = true := by simpa [List.any_cons, h1] using hany
        cases hm : a.1 == m with
        | true =>
          have : m ≠ n := by rintro rfl; rw [h1] at hm; cases hm
          simp [this]
        | false => exact ih hany'
  · rename_i hany
    rw [List.find?_append]
    by_cases hm : m = n
    · subst hm
      have : as.find? (·.1 == m) = none := by
        rw [List.find?_eq_none]; intro x hx h
        exact hany (List.any_eq_true.mpr ⟨x, hx, h⟩)
      simp [this]
    · have : ((n == m) : Bool) = false := by simp [Ne.symm hm]
      simp [hm, this]

theorem setVal_attr (H : Host V) (s : String) (e : El V) (n : String) (hn : n ≠ "value") :
    (e.setVal H s).attr n = e.attr n := by
  unfold El.setVal El.attr
  split
  · rfl
  · dsimp only; rw [find_setAttr]; simp [hn]

theorem removeValue_attr (H : Host V) (e : El V) (n : String) (hn : n ≠ "value") :
    (removeValueAttr H e).attr n = e.attr n := by
  unfold removeValueAttr; split
  · rw [setVal_attr _ _ _ _ hn, attr_removeAttr _ "value" n e.attrs rfl, ite_eq_right hn]; rfl
  · rfl

theorem removeValue_type (H : Host V) (e : El V) : (removeValueAttr H e).type = e.type := by
  unfold removeValueAttr; split <;> simp

theorem removeValue_checkedness (H : Host V) (e : El V) : (removeValueAttr H e).checkedness = e.checkedness := by
  unfold El.checkedness El.dfltChecked
  rw [removeValue_attr H e "checked" (by decide)]
  unfold removeValueAttr; split <;> simp

/-- The value of an element is the result of the sanitization of its type. -/
def Sane (H : Host V) (e : El V) : Prop := ∀ s, e.value = some s → H.san e.type s = s

/-- Removing the `value` attribute keeps the value property; the attribute is then missing, or, for a type whose value
    property reflects it, equal to that property. -/
theorem removeValue_val (J : JsOps V) (H : Host V) (hH : HLaws J H) (e : El V) (hs : Sane H e) :
    (removeValueAttr H e).val H = e.val H ∧ (removeValueAttr H e).attr "value" =
      (if e.ownValue then none else if (e.attr "value").isSome then some (e.val H) else none) := by
  unfold removeValueAttr
  by_cases ho : e.ownValue = true
  · have ho' : ({ e with attrs := removeAttr "value" e.attrs } : El V).ownValue = true := ho
    have hna : (({ e with attrs := removeAttr "value" e.attrs } : El V).attr "value") = none := by
      rw [attr_removeAttr _ "value" "value" e.attrs rfl]; simp
    split
    · refine ⟨by rw [setVal_val H _ _ ho']; exact val_dflt_san J H hH e hs ho, ?_⟩
      have := setVal_attrs H (e.val H) _ ho'
      rw [← hna]; unfold El.attr; rw [this]
    · rename_i h; refine ⟨rfl, ?_⟩; simpa [ho] using h
  · have ho' : ¬ ({ e with attrs := removeAttr "value" e.attrs } : El V).ownValue = true := ho
    rw [ite_eq_right ho]
    split
    · rename_i hsome
      have hattr : ((({ e with attrs := removeAttr "value" e.attrs } : El V).setVal H (e.val H)).attr "value")
          = some (e.val H) := by
        unfold El.setVal El.attr; rw [ite_eq_right ho']; dsimp only; rw [find_setAttr]; simp
      refine ⟨?_, hattr⟩
      generalize e.val H = w at hattr ⊢
      unfold El.val
      rw [ite_eq_right (by unfold El.ownValue at ho' ⊢; rw [setVal_type]; exact ho'), hattr]; rfl
    · rename_i h; exact ⟨rfl, by simpa using h⟩

/-- **What the removal does to an element** (bind.hydrate.remove-defaults): afterwards it has no `checked` attribute, and no
    `value` attribute if its value property is a state of its own; its value and checked properties are as before. For a
    type whose `value` property reflects the attribute (a checkbox, a radio button, a hidden input, a button) keeping the
    property means that the attribute stays. -/
theorem strip_spec (J : JsOps V) (H : Host V) (hH : HLaws J H) (e : El V) (hs : Sane H e) :
    (strip H e).attr "checked" = none ∧
      (strip H e).attr "value" = (if e.ownValue then none else if (e.attr "value").isSome then some (e.val H) else none) ∧
      (strip H e).val H = e.val H ∧ (strip H e).checkedness = e.checkedness ∧ (strip H e).type = e.type := by
  obtain ⟨h1, h2⟩ := removeValue_val J H hH e hs
  unfold strip; dsimp only
  split
  · rename_i hc
    have hv : ({ removeValueAttr H e with
        attrs := removeAttr "checked" (removeValueAttr H e).attrs,
        checked := some (removeValueAttr H e).checkedness } : El V).attr "value" = (removeValueAttr H e).attr "value" := by
      rw [attr_removeAttr _ "checked" "value" _ rfl, ite_eq_right (by decide)]; rfl
    refine ⟨?_, by rw [hv]; exact h2, ?_, ?_, removeValue_type H e⟩
    · rw [attr_removeAttr _ "checked" "checked" _ rfl]; simp
    · rw [← h1]
      unfold El.val El.dflt; rw [hv]; rfl
    · rw [← removeValue_checkedness H e]; rfl
  · rename_i hc
    exact ⟨by simpa using hc, h2, h1, removeValue_checkedness H e, removeValue_type H e⟩

theorem strip_name (H : Host V) (e : El V) : (strip H e).attr "name" = e.attr "name" := by
  unfold strip; dsimp only
  split
  · rw [attr_removeAttr _ "checked" "name" _ rfl, ite_eq_right (by decide)]
    exact removeValue_attr H e "name" (by decide)
  · exact removeValue_attr H e "name" (by decide)

/-- **The attributes after the removal are those of a client mount** (bind.hydrate.remove-defaults): if the template gives
    neither a `value` nor a `checked` attribute, the attributes `A` of the template are left when the server added
    `value`, `checked`, or both. So the defaultValue and the defaultChecked that a later form reset uses are those of
    the element that the client creates. -/
theorem strip_server (H : Host V) (e : El V) (A B : List (String × String)) (ho : e.ownValue = true)
    (he : e.attrs = A ++ B) (hA : ∀ a ∈ A, a.1 ≠ "value" ∧ a.1 ≠ "checked") (hB : ∀ b ∈ B, b.1 = "value" ∨ b.1 = "checked") :
    (strip H e).attrs = A := by
  have hf : ∀ (n : String) (L : List (String × String)), (∀ a ∈ L, a.1 ≠ n) → removeAttr n L = L := by
    intro n L h; unfold removeAttr
    rw [List.filter_eq_self]; intro a ha; simp [h a ha]
  have hattr : ∀ (e' : El V) (n : String), (e'.attr n).isSome = false → removeAttr n e'.attrs = e'.attrs := by
    intro e' n h
    apply hf
    intro a ha hc
    have : e'.attr n = none := by simpa using h
    unfold El.attr at this
    simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq] at this
    exact this a ha hc
  have h1 : (removeValueAttr H e).attrs = removeAttr "value" e.attrs := by
    unfold removeValueAttr; split
    · rw [setVal_attrs]; exact ho
    · rename_i h; exact (hattr e "value" (by simpa using h)).symm
  have h2 : (strip H e).attrs = removeAttr "checked" (removeAttr "value" e.attrs) := by
    unfold strip; dsimp only; split
    · rw [h1]
    · rename_i h; rw [← h1]; exact (hattr _ "checked" (by simpa using h)).symm
  rw [h2, he]
  unfold removeAttr
  rw [List.filter_filter, List.filter_append]
  rw [List.filter_eq_self.mpr (fun a ha => by simp [hA a ha])]
  rw [List.filter_eq_nil_iff.mpr (fun b hb => by rcases hB b hb with h | h <;> simp [h])]
  simp

/-- The microtask of the removal, on the page. -/
theorem runMicro_removeDefaults (E : Env V) (i : Nat) (p : Page V) :
    (runMicro E (.removeDefaults i) p).els i = strip E.H (p.els i) ∧
      (∀ j, j ≠ i → (runMicro E (.removeDefaults i) p).els j = p.els j ∨
        (((removeValueAttr E.H (p.els i)).checkedness && mates (p.els i) (p.els j)) = true ∧
          (runMicro E (.removeDefaults i) p).els j = { p.els j with checked := some false })) ∧
      (runMicro E (.removeDefaults i) p).vars = p.vars ∧ (runMicro E (.removeDefaults i) p).dirty = p.dirty ∧
      (runMicro E (.removeDefaults i) p).error = p.error ∧ (runMicro E (.removeDefaults i) p).sets = p.sets ∧
      (runMicro E (.removeDefaults i) p).resync = p.resync ∧ (runMicro E (.removeDefaults i) p).stale = p.stale ∧
      (runMicro E (.removeDefaults i) p).micro = p.micro := by
  have hm : ∀ (j : Nat) (as : List (String × String)), as = removeAttr "checked" (removeValueAttr E.H (p.els i)).attrs →
      mates ({ removeValueAttr E.H (p.els i) with attrs := as } : El V) (p.els j) = mates (p.els i) (p.els j) := by
    intro j as has
    unfold mates
    rw [attr_removeAttr _ "checked" "name" _ has, ite_eq_right (by decide)]
    have := removeValue_attr E.H (p.els i) "name" (by decide)
    unfold El.attr at this
    rw [this, removeValue_type]; rfl
  unfold runMicro strip
  dsimp only
  simp only [setEl, upd_same]
  split
  · refine ⟨by simp [setChecked], ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro j hj
    unfold setChecked
    dsimp only
    rw [ite_eq_right hj]
    simp only [upd_same, upd_other _ _ _ _ hj]
    rw [hm j _ rfl]
    split
    · rename_i h; exact .inr ⟨h, rfl⟩
    · exact .inl rfl
  · refine ⟨by simp, fun j hj => .inl (by simp [hj]), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## An element with a variable of its own -/

/-- Whether a microtask is about the element `i`. -/
def about (i : Nat) : Micro → Bool
  | .removeDefaults j => j == i
  | .derive j => j == i

/-- The state of an element that nothing but its own effect and its own microtasks touch. -/
structure Alone (E : Env V) (i : Nat) (e : El V) (W : V → Prop) (M : List Micro) (p : Page V) : Prop where
  el : p.els i = e
  var : W (p.vars (E.ctl i).var)
  clean : p.dirty i = false
  micro : p.micro.filter (about i) = M

theorem runEffect_other {E : Env V} {i : Nat} (h : Bool) (j : Nat) (hj : j ≠ i) (hv : (E.ctl j).var ≠ (E.ctl i).var) {p : Page V}
    (hr : (p.els i).type ≠ "radio") :
    (runEffect E h j p).els i = p.els i ∧ (runEffect E h j p).vars (E.ctl i).var = p.vars (E.ctl i).var ∧
      (runEffect E h j p).dirty i = p.dirty i ∧ (runEffect E h j p).micro.filter (about i) = p.micro.filter (about i) := by
  unfold runEffect
  refine ⟨effect_other_eq E h j { p with dirty := upd p.dirty j false } i (Ne.symm hj) hr, effect_vars_other E h j _ _ hv, ?_, ?_⟩
  · rw [effect_dirty_other E h j _ i (Ne.symm hv)]; simp [Ne.symm hj]
  · unfold effectBody; dsimp only
    split
    · split <;> rfl
    · rfl
    · split
      · rw [List.filter_append]; simp [about, hj]
      · rfl
    · rfl
    · split <;> simp [setEl]
    · rfl

theorem setup_other {E : Env V} {i : Nat} (h : Bool) (j : Nat) (hj : j ≠ i) (hv : (E.ctl j).var ≠ (E.ctl i).var) {p : Page V}
    (hr : (p.els i).type ≠ "radio") (he : p.error = none) :
    (setup E h j p).els i = p.els i ∧ (setup E h j p).vars (E.ctl i).var = p.vars (E.ctl i).var ∧
      (setup E h j p).dirty i = p.dirty i ∧ (setup E h j p).micro.filter (about i) = p.micro.filter (about i) := by
  rw [setup_eq E h j p he]
  obtain ⟨a, b, c, d⟩ := runEffect_other h j hj hv (p := setupPre E h j p) (by simpa using hr)
  refine ⟨by rw [a]; simp, by rw [b]; exact setupPre_vars_other E h j p _ hv,
    by rw [c]; exact setupPre_dirty_other E h j p i (Ne.symm hv), ?_⟩
  rw [d]; unfold setupPre; dsimp only
  split <;> split <;> simp [List.filter_append, about, hj]

/-- The microtasks that the setup of `i` queues, if it is not a member of a group. -/
theorem setup_micro_self {E : Env V} {i : Nat} (h : Bool) {p : Page V} (he : p.error = none)
    (hg : ∀ a b c, (E.ctl i).kind ≠ .group a b c) :
    (setup E h i p).micro.filter (about i) = p.micro.filter (about i) ++
      (if h && (E.ctl i).removes (p.els i).type then [.removeDefaults i] else []) := by
  rw [setup_eq E h i p he]
  have h1 : (runEffect E h i (setupPre E h i p)).micro = (setupPre E h i p).micro := by
    unfold runEffect effectBody; dsimp only
    split
    · split <;> rfl
    · rfl
    · rename_i a b c hk; exact absurd hk (hg a b c)
    · rfl
    · split <;> simp [setEl]
    · rfl
  rw [h1]; unfold setupPre; dsimp only
  split <;> split <;> simp [List.filter_append, about]

section
variable [DecidableEq V]

theorem alone_flush {E : Env V} {i : Nat} (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) {e : El V}
    {W : V → Prop} {M} (hr : e.type ≠ "radio") (hu : ∀ σ, e.content.update E.J (E.ctl i).frozen σ = e.content)
    {p : Page V} (h : Alone E i e W M p) : Alone E i e W M (flush E p) := by
  refine flushLoop_inv E (Alone E i e W M) (fun q _ _ hq => ?_) (fun j q _ _ hj hd hq => ?_)
    (fun q x hq => ⟨hq.el, hq.var, hq.clean, hq.micro⟩) _ p h
  · refine ⟨?_, hq.var, hq.clean, hq.micro⟩
    unfold updateContents; dsimp only
    split
    · rw [hq.el, hu]
    · exact hq.el
  · have hji : j ≠ i := by rintro rfl; rw [hq.clean] at hd; cases hd
    obtain ⟨a, b, c, d⟩ := runEffect_other (E := E) false j hji (hsole j hj hji) (p := q) (by rw [hq.el]; exact hr)
    exact ⟨by rw [a]; exact hq.el, by rw [b]; exact hq.var, by rw [c]; exact hq.clean, by rw [d]; exact hq.micro⟩

omit [DecidableEq V] in
theorem runMicro_error (E : Env V) (m : Micro) (p : Page V) : (runMicro E m p).error = p.error := by
  cases m with
  | removeDefaults i => exact (runMicro_removeDefaults E i p).2.2.2.2.1
  | derive i => simp [runMicro]

omit [DecidableEq V] in
theorem drain_error (E : Env V) (p : Page V) : (drain E p).error = p.error := by
  unfold drain; simp only [memo_eq]
  split
  · rfl
  · have : ∀ (l : List Micro) (q : Page V), (l.foldl (fun q m => runMicro E m q) q).error = q.error := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons m l ih => intro q; rw [List.foldl_cons, ih, runMicro_error]
    rw [this]

theorem tick_error_none (E : Env V) (p : Page V) (h : (tick E p).error = none) :
    (flush E (drain E p)).error = none ∧ p.error = none := by
  have h1 : (flush E (drain E p)).error = none := by
    unfold tick at h
    simp only [memo_eq] at h
    split at h
    · exact h
    · have : ∀ (l : List (Nat × V)) (q : Page V), (l.foldl (fun q r => runResync E r q) q).error = q.error := by
        intro l
        induction l with
        | nil => exact fun _ => rfl
        | cons r l ih =>
          intro q; rw [List.foldl_cons, ih]; unfold runResync; dsimp only
          split
          · rfl
          · split <;> rfl
      rw [this] at h; exact h
  exact ⟨h1, by rw [← drain_error E p]; exact flush_error_none E _ h1⟩

omit [DecidableEq V] in
theorem alone_drain {E : Env V} {i : Nat} (hi : i < E.n) (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var)
    {W : V → Prop} (r : Bool) {e : El V} {p : Page V} (hr : e.type ≠ "radio") (he : p.error = none)
    (hm : ∀ j, .derive j ∈ p.micro → j < E.n)
    (h : Alone E i e W (if r then [.removeDefaults i] else []) p) :
    Alone E i (if r then strip E.H e else e) W [] (drain E p) := by
  have key : ∀ (l : List Micro) (e : El V) (r : Bool) (q : Page V), e.type ≠ "radio" → (∀ j, .derive j ∈ l → j < E.n) →
      l.filter (about i) = (if r then [.removeDefaults i] else []) → q.els i = e → W (q.vars (E.ctl i).var) → q.dirty i = false →
      q.micro = [] → Alone E i (if r then strip E.H e else e) W [] (l.foldl (fun q m => runMicro E m q) q) := by
    intro l
    induction l with
    | nil =>
      intro e r q _ _ hf h1 h2 h3 h4
      have : r = false := by
        cases r with
        | false => rfl
        | true => simp at hf
      subst this
      exact ⟨h1, h2, h3, by simp [h4]⟩
    | cons m l ih =>
      intro e r q hr hd hf h1 h2 h3 h4
      rw [List.foldl_cons]
      have hd' : ∀ j, .derive j ∈ l → j < E.n := fun j hj => hd j (by simp [hj])
      cases m with
      | removeDefaults j =>
        obtain ⟨a, b, c, d, _, _, _, _, m1⟩ := runMicro_removeDefaults E j q
        by_cases hj : j = i
        · subst hj
          have hr' : r = true ∧ l.filter (about j) = [] := by
            rw [List.filter_cons] at hf; simp only [about, beq_self_eq_true, ite_true] at hf
            cases r <;> simp_all
          obtain ⟨rfl, hl⟩ := hr'
          have := ih (strip E.H e) false _ (by
            rw [show (strip E.H e).type = e.type from by unfold strip; dsimp only; split <;> exact removeValue_type E.H e]
            exact hr) hd' (by simpa using hl) (by rw [a, h1]) (by rw [c]; exact h2) (by rw [d]; exact h3) (by rw [m1]; exact h4)
          simpa using this
        · have hl : l.filter (about i) = (if r then [.removeDefaults i] else []) := by
            rw [List.filter_cons] at hf; simpa [about, hj] using hf
          refine ih e r _ hr hd' hl ?_ (by rw [c]; exact h2) (by rw [d]; exact h3) (by rw [m1]; exact h4)
          rcases b i (Ne.symm hj) with b | ⟨b, _⟩
          · rw [b, h1]
          · rw [h1] at b; simp [mates, hr] at b
      | derive j =>
        have hj : j ≠ i := by
          rintro rfl
          rw [List.filter_cons] at hf; simp only [about, beq_self_eq_true, ite_true] at hf
          cases r <;> simp at hf
        have hl : l.filter (about i) = (if r then [.removeDefaults i] else []) := by
          rw [List.filter_cons] at hf; simpa [about, hj] using hf
        have hv := hsole j (hd j (by simp)) hj
        refine ih e r _ hr hd' hl (by simpa [runMicro] using h1) ?_ ?_ (by simpa [runMicro] using h4)
        · unfold runMicro; rw [setVar_other _ _ _ _ _ (Ne.symm hv)]; exact h2
        · unfold runMicro; rw [setVar_dirty_other _ _ _ _ _ (Ne.symm hv)]; exact h3
  have hdr : drain E p = p.micro.foldl (fun q m => runMicro E m q) { p with micro := [] } := by
    unfold drain
    rw [ite_eq_right (by simp [he])]
    simp only [memo_eq]
  rw [hdr]
  exact key p.micro e r { p with micro := [] } hr hm h.micro h.el h.var h.clean rfl

omit [DecidableEq V] in
theorem setups_derive (E : Env V) (h : Bool) (p : Page V) (hp : ∀ j, .derive j ∈ p.micro → j < E.n) :
    ∀ k, k ≤ E.n → ∀ j, .derive j ∈ (setups E h p k).micro → j < E.n := by
  refine setups_inv E h (fun q => ∀ j, .derive j ∈ q.micro → j < E.n) (fun i q hi he hq => ?_) p hp
  rw [setup_eq E h i q he]
  have hpre : ∀ j, .derive j ∈ (setupPre E h i q).micro → j < E.n := by
    intro j hj; unfold setupPre at hj; dsimp only at hj
    split at hj <;> split at hj <;> first | exact hq j hj | (simp at hj; exact hq j hj)
  intro j hj
  unfold runEffect effectBody at hj
  dsimp only at hj
  split at hj
  · split at hj <;> exact hpre j hj
  · exact hpre j hj
  · split at hj
    · simp only [List.mem_append, List.mem_singleton, Micro.derive.injEq] at hj
      rcases hj with hj | hj
      · exact hpre j hj
      · rw [hj]; exact hi
    · exact hpre j hj
  · exact hpre j hj
  · split at hj
    · exact hpre j hj
    · simp only [setVar_micro] at hj; exact hpre j hj
    · exact hpre j hj
  · exact hpre j hj

theorem flush_resync (E : Env V) (p : Page V) : (flush E p).resync = p.resync :=
  flushLoop_inv E (fun q => q.resync = p.resync) (fun _ _ _ hp => hp)
    (fun j q _ _ _ _ hp => by unfold runEffect; rw [effect_resync]; exact hp) (fun _ _ hp => hp) _ p rfl

/-- The element after the page has been mounted (or hydrated) and a tick has passed, when its own setup leaves it as
    `e'`. -/
def settledEl (E : Env V) (h : Bool) (i : Nat) (e' : El V) : El V :=
  if h && (E.ctl i).removes e'.type then strip E.H e' else e'

/-- **The setup of an element decides its state after the mount** (sec-bind-runtime-setup, sec-bind-hydration). In a page of
    any elements, let `i` be an element that is not a radio button nor a member of a group, whose variable no other element
    binds. If the setup of `i`, in any page in which `i` and its variable are as at the start, gives the element `e'` and a
    variable with `W`, then after the mount (or the hydration) of the page and a tick, without error, the element is `e'`, in
    hydration with its default attributes removed, and its variable has `W`. -/
theorem sole_mount {E : Env V} (h : Bool) {i : Nat} (hi : i < E.n)
    (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (hg : ∀ a b c, (E.ctl i).kind ≠ .group a b c)
    (p : Page V) (hm : p.micro = []) (hrs : p.resync = []) (hr : (p.els i).type ≠ "radio") {e' : El V} {W : V → Prop}
    (ht : e'.type = (p.els i).type) (hu : ∀ σ, e'.content.update E.J (E.ctl i).frozen σ = e'.content)
    (hlocal : ∀ q : Page V, q.error = none → q.els i = p.els i → q.vars (E.ctl i).var = p.vars (E.ctl i).var →
      (setup E h i q).els i = e' ∧ W ((setup E h i q).vars (E.ctl i).var) ∧ (setup E h i q).dirty i = false)
    (hdone : (tick E (mount E h p)).error = none) :
    (tick E (mount E h p)).els i = settledEl E h i e' ∧ W ((tick E (mount E h p)).vars (E.ctl i).var) := by
  obtain ⟨hf, hme⟩ := tick_error_none E _ hdone
  have hse : (setups E h p E.n).error = none := flush_error_none E _ hme
  have h1 : Alone E i e' W (if h && (E.ctl i).removes e'.type then [.removeDefaults i] else []) (setups E h p E.n) := by
    refine setups_at E h
      (fun q => q.els i = p.els i ∧ q.vars (E.ctl i).var = p.vars (E.ctl i).var ∧ q.micro.filter (about i) = [])
      _ i hi (fun j q hj hji he hq => ?_) (fun q he hq => ?_) (fun j q hj hji he hq => ?_) p ⟨rfl, rfl, by simp [hm]⟩ hse
    · obtain ⟨a, b, _, d⟩ := setup_other (E := E) h j hji (hsole j hj hji) (p := q) (by rw [hq.1]; exact hr) he
      exact ⟨by rw [a]; exact hq.1, by rw [b]; exact hq.2.1, by rw [d]; exact hq.2.2⟩
    · obtain ⟨a, b, c⟩ := hlocal q he hq.1 hq.2.1
      refine ⟨a, b, c, ?_⟩
      rw [setup_micro_self h he hg, hq.2.2, hq.1, ht]; rfl
    · obtain ⟨a, b, c, d⟩ := setup_other (E := E) h j hji (hsole j hj hji) (p := q) (by rw [hq.el, ht]; exact hr) he
      exact ⟨by rw [a]; exact hq.el, by rw [b]; exact hq.var, by rw [c]; exact hq.clean, by rw [d]; exact hq.micro⟩
  have hder := setups_derive E h p (by simp [hm]) E.n (Nat.le_refl _)
  have h2 := alone_flush hsole (by rw [ht]; exact hr) hu h1
  have h3 := alone_drain hi hsole _ (by rw [ht]; exact hr) hme
    (by
      have := flush_micro E (setups E h p E.n) _ rfl
      unfold mount; rw [this]; exact hder) h2
  have hcontent : (if (h && (E.ctl i).removes e'.type) = true then strip E.H e' else e').content = e'.content := by
    split
    · unfold strip removeValueAttr; dsimp only; split <;> split <;> simp
    · rfl
  have htype : (if (h && (E.ctl i).removes e'.type) = true then strip E.H e' else e').type = e'.type := by
    split
    · unfold strip; dsimp only; split <;> exact removeValue_type E.H e'
    · rfl
  have h4 := alone_flush hsole (by rw [htype, ht]; exact hr) (by rw [hcontent]; exact hu) h3
  have hresync : (flush E (drain E (mount E h p))).resync = [] := by
    rw [flush_resync]
    have hd : ∀ q : Page V, (drain E q).resync = q.resync := by
      intro q; unfold drain; simp only [memo_eq]
      split
      · rfl
      · have : ∀ (l : List Micro) (q : Page V), (l.foldl (fun q m => runMicro E m q) q).resync = q.resync := by
          intro l
          induction l with
          | nil => exact fun _ => rfl
          | cons m l ih =>
            intro q; rw [List.foldl_cons, ih]
            cases m with
            | removeDefaults i => exact (runMicro_removeDefaults E i q).2.2.2.2.2.2.1
            | derive i => simp [runMicro]
        rw [this]
    rw [hd]; unfold mount; rw [flush_resync]
    refine setups_inv E h (fun q => q.resync = []) (fun j q _ he hq => ?_) p hrs E.n (Nat.le_refl _)
    rw [setup_eq E h j q he]; unfold runEffect; rw [effect_resync]
    show (setupPre E h j q).resync = []
    rw [setupPre_resync]; exact hq
  have htick : tick E (mount E h p) = { flush E (drain E (mount E h p)) with resync := [] } := by
    unfold tick; dsimp only
    rw [ite_eq_right (by simp [hf]), hresync]; rfl
  rw [htick]
  exact ⟨h4.el, h4.var⟩

/-! ## bind.hydrate.user-input -/

omit [DecidableEq V] in
/-- The binding effect of `bind:value` leaves an input as it is when the bound value is the converted value of the input,
    or strictly equal to it. -/
theorem valueEffect_conv {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) {T A} {e : El V} (hb : Base E.H T A e) (v : V)
    (hv : v = e.conv E.J (e.val E.H) ∨ E.J.strictEq (e.conv E.J (e.val E.H)) v = true) :
    valueEffect E.J E.H E.dev v e = .ok e := by
  have hs : E.J.strictEq v (e.conv E.J (e.val E.H)) = true := by
    rcases hv with rfl | hv
    · exact conv_refl hJ hH hb
    · rw [strict_symm _ hJ]; exact hv
  unfold valueEffect
  rw [ite_eq_right (by simp [(own_not_checkbox hb.own).1])]
  by_cases hnl : e.numLike = true
  · rw [ite_eq_left]
    unfold El.conv at hs; rw [ite_eq_left hnl] at hs
    simp only [hnl, Bool.true_and]; exact hs
  · rw [ite_eq_right (by simp [hnl])]
    unfold El.conv at hs; rw [ite_eq_right hnl] at hs
    split
    · rfl
    · first | rfl | rw [ite_eq_left hs]

omit [DecidableEq V] in
theorem setup_dirty_self (E : Env V) (h : Bool) (i : Nat) (p : Page V) (he : p.error = none)
    (hk : ∀ q, (E.ctl i).kind ≠ .content q) : (setup E h i p).dirty i = false := by
  rw [setup_eq E h i p he]; unfold runEffect
  rw [(effect_vars_kind E h i _ hk).2.1]; simp

omit [DecidableEq V] in
/-- The setup of `bind:value` that assigns (step 4 of sec-bindvalue): the element is unchanged and its variable has the
    converted value. -/
theorem setup_value_assigns {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) (h : Bool) {i : Nat}
    (hk : (E.ctl i).kind = .value) (p : Page V) (he : p.error = none) {T A} (hb : Base E.H T A (p.els i))
    (hs : valueSetup E.J E.H h (p.vars (E.ctl i).var) (p.els i) = some ((p.els i).conv E.J ((p.els i).val E.H))) :
    (setup E h i p).els i = p.els i ∧
      ((setup E h i p).vars (E.ctl i).var = (p.els i).conv E.J ((p.els i).val E.H) ∨
        E.J.strictEq ((p.els i).conv E.J ((p.els i).val E.H)) ((setup E h i p).vars (E.ctl i).var) = true) := by
  have hsv : setupValue E h i p = some ((p.els i).conv E.J ((p.els i).val E.H)) := by
    simp only [setupValue, hk]; exact hs
  have hpre := (setupPre_some E h i p _ hsv).1
  have hpre' : (setupPre E h i p).vars (E.ctl i).var = (p.els i).conv E.J ((p.els i).val E.H) ∨
      E.J.strictEq ((p.els i).conv E.J ((p.els i).val E.H)) ((setupPre E h i p).vars (E.ctl i).var) = true := by
    rcases hpre with h' | ⟨h', h''⟩
    · exact .inl h'
    · exact .inr (by rw [h'']; exact h')
  have hq : setup E h i p = setEl i (p.els i) { setupPre E h i p with dirty := upd (setupPre E h i p).dirty i false } := by
    rw [setup_eq E h i p he]
    unfold runEffect effectBody
    simp only [hk, setupPre_els]
    rw [valueEffect_conv hJ hH hb _ hpre']
  rw [hq]
  exact ⟨by simp [setEl], hpre'⟩

/-- **Hydration keeps what the user entered** (bind.hydrate.user-input, for `bind:value`). In a page of any elements, let `i`
    be an input or a textarea with `bind:value` (whose value property is a state of its own), whose variable no other
    element binds. If its value property differs from its defaultValue when the page is hydrated, then after the hydration
    of the page and a tick it has the same value property, and its variable has that value, converted as for an `input`
    event (or a value strictly equal to it that it had before). -/
theorem hydrate_value {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .value) (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (hm : p.micro = []) (hrs : p.resync = []) {T A} (hb : Base E.H T A (p.els i))
    (hu : ∀ σ, (p.els i).content.update E.J (E.ctl i).frozen σ = (p.els i).content)
    (hd : (p.els i).dflt ≠ (p.els i).val E.H) :
    let q := tick E (mount E true p)
    let w := (p.els i).conv E.J ((p.els i).val E.H)
    q.error = none →
      (q.els i).val E.H = (p.els i).val E.H ∧ (q.vars (E.ctl i).var = w ∨ E.J.strictEq w (q.vars (E.ctl i).var) = true) := by
  intro q w hdone
  obtain ⟨h1, h2⟩ := sole_mount (W := fun v => v = w ∨ E.J.strictEq w v = true) true hi hsole (by simp [hk]) p hm hrs
    (own_not_checkbox hb.own).2 rfl hu (fun q he h1 h2 => by
      have := setup_value_assigns hJ hH true hk q he (by rw [h1]; exact hb) (by
        rw [h1]; simp [valueSetup, hd])
      rw [h1] at this
      exact ⟨this.1, this.2, setup_dirty_self E true i q he (by simp [hk])⟩) hdone
  refine ⟨?_, h2⟩
  rw [h1]; unfold settledEl; split
  · exact (strip_spec E.J E.H hH _ hb.sane).2.2.1
  · rfl

/-- **Hydration keeps a checkbox that the user changed** (bind.hydrate.user-input, for `bind:checked`). In a page of any
    elements, let `i` be a checkbox with `bind:checked` whose variable no other element binds. If its checked property
    differs from its defaultChecked when the page is hydrated, then after the hydration of the page and a tick it has the
    same checked property, and its variable has that Boolean (or a value strictly equal to it). -/
theorem hydrate_checked {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .checked) (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (hm : p.micro = []) (hrs : p.resync = []) (ht : (p.els i).type = "checkbox") (hsane : Sane E.H (p.els i))
    (hu : ∀ σ, (p.els i).content.update E.J (E.ctl i).frozen σ = (p.els i).content)
    (hd : (p.els i).dfltChecked ≠ (p.els i).checkedness) :
    let q := tick E (mount E true p)
    let w := E.J.bool (p.els i).checkedness
    q.error = none →
      (q.els i).checkedness = (p.els i).checkedness ∧ (q.vars (E.ctl i).var = w ∨ E.J.strictEq w (q.vars (E.ctl i).var) = true) := by
  intro q w hdone
  obtain ⟨h1, h2⟩ := sole_mount (W := fun v => v = w ∨ E.J.strictEq w v = true)
    (e' := { p.els i with checked := some (p.els i).checkedness }) true hi hsole (by simp [hk]) p hm hrs
    (by rw [ht]; decide) rfl hu (fun q he h1 h2 => by
      have hs : setupValue E true i q = some w := by simp [setupValue, hk, checkedSetup, h1, hd, w]
      have hpre := (setupPre_some E true i q w hs).1
      have hpre' : (setupPre E true i q).vars (E.ctl i).var = w ∨
          E.J.strictEq w ((setupPre E true i q).vars (E.ctl i).var) = true := by
        rcases hpre with h' | ⟨h', h''⟩
        · exact .inl h'
        · exact .inr (by rw [h'']; exact h')
      have htb : E.J.toBool ((setupPre E true i q).vars (E.ctl i).var) = (p.els i).checkedness := by
        rcases hpre' with h' | h'
        · rw [h']; exact hJ.base.toBool_bool _
        · rw [← hJ.cong_toBool _ _ h']; exact hJ.base.toBool_bool _
      refine ⟨?_, ?_, setup_dirty_self E true i q he (by simp [hk])⟩
      · rw [setup_eq E true i q he]; unfold runEffect effectBody
        simp only [hk]
        rw [setChecked_self, htb]; simp [h1]
      · rw [setup_eq E true i q he]; unfold runEffect
        rw [(effect_vars_kind E true i _ (by simp [hk])).1]; exact hpre') hdone
  refine ⟨?_, h2⟩
  rw [h1]; unfold settledEl; split
  · exact Eq.trans
      (strip_spec E.J E.H hH { p.els i with checked := some (p.els i).checkedness } hsane).2.2.2.1 rfl
  · rfl

/-! ## bind.hydrate.files -/

/-- **Hydration assigns the files of the input** (bind.hydrate.files). In a page of any elements, let `i` be an input with
    `bind:files` whose variable no other element binds, and let its files property be the FileList `f` when the page is
    hydrated. Whatever the bound value was, after the hydration of the page and a tick the variable is `f`, and the
    input still has it. (`hF`: a FileList is an object, strictly equal only to itself.) -/
theorem hydrate_files {E : Env V} {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .files) (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (hm : p.micro = []) (hrs : p.resync = []) (ht : (p.els i).type = "file")
    (hu : ∀ σ, (p.els i).content.update E.J (E.ctl i).frozen σ = (p.els i).content) (f : V)
    (hf : (p.els i).files = some f) (hF : ∀ a, E.J.strictEq f a = true → a = f) :
    let q := tick E (mount E true p)
    q.error = none → q.vars (E.ctl i).var = f ∧ (q.els i).files = some f := by
  intro q hdone
  obtain ⟨h1, h2⟩ := sole_mount (W := fun v => v = f) (e' := p.els i) true hi hsole (by simp [hk]) p hm hrs
    (by rw [ht]; decide) rfl hu (fun q he h1 h2 => by
      have hs : setupValue E true i q = some f := by simp [setupValue, hk, h1, hf]
      have hpre : (setupPre E true i q).vars (E.ctl i).var = f := by
        rcases (setupPre_some E true i q f hs).1 with h' | ⟨h', h''⟩
        · exact h'
        · rw [h'']; exact hF _ h'
      refine ⟨?_, ?_, setup_dirty_self E true i q he (by simp [hk])⟩
      · rw [setup_eq E true i q he]; unfold runEffect effectBody
        simp only [hk, setEl, upd_same, setupPre_els, h1]
        rw [hpre]; unfold filesEffect; split
        · rw [← hf]
        · rfl
      · rw [setup_eq E true i q he]; unfold runEffect
        rw [(effect_vars_kind E true i _ (by simp [hk])).1]; exact hpre) hdone
  refine ⟨h2, ?_⟩
  rw [h1]; unfold settledEl Ctl.removes; simp [hk, hf]

/-! ## bind.value.textarea and bind.hydrate.textarea-children -/

/-- **A nullish bound value after the mount of a page** (bind.value.default-value, bind.value.textarea,
    bind.hydrate.textarea-children). In a page of any elements, mounted or hydrated, let `i` have `bind:value`, a
    variable that no other element binds and that is undefined or null, and a value property that is not the empty
    String. After the mount and a tick it still has that value property, and the variable has that value, converted as for
    an `input` event. -/
theorem mount_nullish {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) (h : Bool) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .value) (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (hm : p.micro = []) (hrs : p.resync = []) {T A} (hb : Base E.H T A (p.els i))
    (hu : ∀ σ, (p.els i).content.update E.J (E.ctl i).frozen σ = (p.els i).content)
    (hn : E.J.nullish (p.vars (E.ctl i).var) = true) (hv : (p.els i).val E.H ≠ "") :
    let q := tick E (mount E h p)
    q.error = none → (q.els i).val E.H = (p.els i).val E.H ∧
      q.vars (E.ctl i).var = (p.els i).conv E.J ((p.els i).val E.H) := by
  intro q hdone
  obtain ⟨h1, h2⟩ := sole_mount (W := fun v => v = (p.els i).conv E.J ((p.els i).val E.H)) h hi hsole (by simp [hk]) p hm hrs
    (own_not_checkbox hb.own).2 rfl hu (fun q he h1 h2 => by
      have := setup_default hJ hH h i hk q he (by rw [h1]; exact hb) (by rw [h2]; exact hn) (by rw [h1]; exact hv)
      rw [h1] at this
      exact ⟨this.2.2.1, this.1, setup_dirty_self E h i q he (by simp [hk])⟩) hdone
  refine ⟨?_, h2⟩
  rw [h1]; unfold settledEl; split
  · exact (strip_spec E.J E.H hH _ hb.sane).2.2.1
  · rfl

/-- The element of a `textarea` with `bind:value` and the children text `s`, as a client mount creates it. -/
def textareaEl (as : List (String × String)) (s : String) : El V := El.fresh "textarea" as (.dom [.text s]) none

omit [DecidableEq V] in
theorem textarea_base (H : Host V) (as : List (String × String)) (s : String) :
    Base H "textarea" as (textareaEl as s : El V) :=
  ⟨by simp [textareaEl, El.fresh, El.ownValue, reflectingTypes], rfl, rfl, fun _ => ⟨_, rfl⟩, fun _ h => by simp [textareaEl, El.fresh] at h⟩

omit [DecidableEq V] in
theorem textarea_val (H : Host V) (as : List (String × String)) (s : String) :
    (textareaEl as s : El V).val H = H.san "textarea" s := by
  simp [textareaEl, El.fresh, El.val, El.ownValue, reflectingTypes, El.dflt, Content.nodes, textContents, DNode.textContent]

omit [DecidableEq V] in
/-- **The server renders the children of a `textarea` with a nullish bound value**, so the parser gives the element that a
    client mount creates (bind.server.textarea, bind.hydrate.textarea-children). -/
theorem serverEl_textarea (E : Env V) (σ : Store V) (c : Ctl V) (as : List (String × String)) (s : String)
    (hk : c.kind = .value) (hn : E.J.nullish (σ c.var) = true) :
    serverEl E σ none c ⟨"textarea", as, [.text s]⟩ = textareaEl as s ∧
      clientEl E.J σ none ⟨"textarea", as, [.text s]⟩ = textareaEl as s := by
  have hc : clientEl E.J σ none ⟨"textarea", as, [.text s]⟩ = textareaEl as s := by
    simp [clientEl, creates, create, Insts.dom, Inst.dom, textareaEl]
  refine ⟨?_, hc⟩
  unfold serverEl
  simp only [hk, hc]
  have : E.J.toB.nullish (σ c.var) = true := hn
  simp [serverValueAttr, this]

/-- **The children of a hydrated `textarea` are its value** (bind.hydrate.textarea-children, bind.value.textarea). In a page of
    any elements, mounted (`h` false) or hydrated from the server output (`h` true), let `i` be a `textarea` with
    `bind:value` and the text `s` as children, whose value `H.san "textarea" s` is not empty, and let its variable, which no
    other element binds, be undefined or null. After the mount and a tick, its value property is the value of the
    children, and its variable is that String: the same in both cases. -/
theorem hydrate_textarea {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) (h : Bool) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .value) (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (hm : p.micro = []) (hrs : p.resync = []) (as : List (String × String)) (s : String)
    (he : p.els i = if h then serverEl E p.vars none (E.ctl i) ⟨"textarea", as, [.text s]⟩
      else clientEl E.J p.vars none ⟨"textarea", as, [.text s]⟩)
    (hn : E.J.nullish (p.vars (E.ctl i).var) = true) (hs : E.H.san "textarea" s ≠ "") :
    let q := tick E (mount E h p)
    q.error = none → (q.els i).val E.H = E.H.san "textarea" s ∧ q.vars (E.ctl i).var = E.J.str (E.H.san "textarea" s) := by
  intro q hdone
  have hel : p.els i = textareaEl as s := by
    obtain ⟨h1, h2⟩ := serverEl_textarea E p.vars (E.ctl i) as s hk hn
    rw [he]; split
    · exact h1
    · exact h2
  have hv : (p.els i).val E.H = E.H.san "textarea" s := by rw [hel]; exact textarea_val E.H as s
  have := mount_nullish hJ hH h hi hk hsole p hm hrs (T := "textarea") (A := as) (by rw [hel]; exact textarea_base E.H as s)
    (fun σ => by rw [hel]; rfl) hn (by rw [hv]; exact hs) hdone
  rw [hv] at this
  refine ⟨this.1, ?_⟩
  rw [this.2]
  unfold El.conv; rw [ite_eq_right]
  rw [hel]; simp [textareaEl, El.fresh, El.numLike]

/-- **Any other bound value replaces the children** (bind.value.textarea). In a mounted page of any elements, let `i` be a
    `textarea` with `bind:value` and the text `s` as children, and let the value of its variable after the mount, `v`, be
    neither undefined nor null. Then its value property is the String of `v`, with the line breaks of a `textarea`, and
    not the children. -/
theorem mount_textarea {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .value) (p : Page V) (as : List (String × String)) (s : String)
    (he : p.els i = textareaEl as s) (hdone : (mount E false p).error = none)
    (hn : E.J.nullish ((mount E false p).vars (E.ctl i).var) = false) :
    ∃ t, textOf E.J .string ((mount E false p).vars (E.ctl i).var) = some t ∧
      ((mount E false p).els i).val E.H = E.H.san "textarea" t := by
  have hb : Base E.H "textarea" as (p.els i) := by rw [he]; exact textarea_base E.H as s
  have hq := keep_flush hH hi hk (keep_setups' hH hi hk false hb)
  have hsh := hq.shown hdone ((flush_done E _ hdone).2 i hi)
  have ht := hq.base.type
  rcases hsh with ⟨t, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | h1
  · have hn' : E.J.nullish ((flush E (setups E false p E.n)).vars (E.ctl i).var) = false := hn
    unfold outText at h1; rw [ite_eq_right (by simp [hn'])] at h1
    exact ⟨t, h1, by rw [ht] at h2; exact h2⟩
  · rw [numLike_iff, ht] at h1; simp at h1
  · rw [ht] at h1; simp at h1
  · refine ⟨_, strict_text E.J hJ h1 .string, ?_⟩
    have := val_dflt_san E.J E.H hH _ hq.base.sane hq.base.own
    rw [ht] at this; exact this.symm

/-! ## bind.hydrate.remove-defaults -/

/-- At most one radio button of a group of the host is checked (HTML). -/
def RadioOk (p : Page V) : Prop :=
  ∀ i j, i ≠ j → mates (p.els i) (p.els j) = true → (p.els i).checkedness = true → (p.els j).checkedness = false

omit [DecidableEq V] in
theorem mates_congr {a a' b b' : El V} (h1 : a'.type = a.type) (h2 : a'.attr "name" = a.attr "name")
    (h3 : b'.type = b.type) (h4 : b'.attr "name" = b.attr "name") : mates a' b' = mates a b := by
  unfold mates; rw [h1, h2, h3, h4]

omit [DecidableEq V] in
theorem radioOk_congr {p q : Page V} (h : RadioOk p) (ht : ∀ i, (q.els i).type = (p.els i).type)
    (hn : ∀ i, (q.els i).attr "name" = (p.els i).attr "name")
    (hc : ∀ i, (q.els i).checkedness = (p.els i).checkedness) : RadioOk q := by
  intro i j hij hm hi
  rw [mates_congr (ht i) (hn i) (ht j) (hn j)] at hm
  rw [hc] at hi ⊢; exact h i j hij hm hi

omit [DecidableEq V] in
/-- **The removal of the default attributes, for a whole page** (bind.hydrate.remove-defaults): after the microtasks of
    hydration, no element for which the removal was queued has a `checked` attribute, nor, if its value property is a
    state of its own, a `value` attribute; and the value property and the checked property of every element of the page are
    what they were before. -/
theorem drain_removes {E : Env V} (hH : HLaws E.J E.H) (p : Page V) (he : p.error = none) (ho : RadioOk p)
    (hs : ∀ i, Sane E.H (p.els i)) :
    (∀ i, .removeDefaults i ∈ p.micro → ((drain E p).els i).attr "checked" = none ∧
        ((p.els i).ownValue = true → ((drain E p).els i).attr "value" = none)) ∧
      (∀ i, ((drain E p).els i).val E.H = (p.els i).val E.H ∧ ((drain E p).els i).checkedness = (p.els i).checkedness ∧
        ((drain E p).els i).type = (p.els i).type) := by
  have key : ∀ (l : List Micro) (q : Page V), RadioOk q → (∀ i, Sane E.H (q.els i)) →
      let r := l.foldl (fun q m => runMicro E m q) q
      (∀ i, (.removeDefaults i ∈ l ∨ (q.els i).attr "checked" = none) → (r.els i).attr "checked" = none) ∧
      (∀ i, (q.els i).ownValue = true → (.removeDefaults i ∈ l ∨ (q.els i).attr "value" = none) → (r.els i).attr "value" = none) ∧
      (∀ i, (r.els i).val E.H = (q.els i).val E.H ∧ (r.els i).checkedness = (q.els i).checkedness ∧
        (r.els i).type = (q.els i).type) := by
    intro l
    induction l with
    | nil => intro q _ _; exact ⟨fun i h => by simpa using h, fun i _ h => by simpa using h, fun i => ⟨rfl, rfl, rfl⟩⟩
    | cons m l ih =>
      intro q hok hsane
      dsimp only
      rw [List.foldl_cons]
      -- one microtask
      have hone : (∀ i, .removeDefaults i = m → ((runMicro E m q).els i).attr "checked" = none) ∧
          (∀ i, (q.els i).ownValue = true → .removeDefaults i = m → ((runMicro E m q).els i).attr "value" = none) ∧
          (∀ i, (q.els i).attr "checked" = none → ((runMicro E m q).els i).attr "checked" = none) ∧
          (∀ i, (q.els i).ownValue = true → (q.els i).attr "value" = none → ((runMicro E m q).els i).attr "value" = none) ∧
          (∀ i, ((runMicro E m q).els i).val E.H = (q.els i).val E.H ∧
            ((runMicro E m q).els i).checkedness = (q.els i).checkedness ∧ ((runMicro E m q).els i).type = (q.els i).type ∧
            ((runMicro E m q).els i).attr "name" = (q.els i).attr "name" ∧ Sane E.H ((runMicro E m q).els i)) := by
        cases m with
        | derive j =>
          have : (runMicro E (.derive j) q).els = q.els := by simp [runMicro]
          rw [this]
          exact ⟨fun i h => (by cases h), fun i _ h => (by cases h), fun i h => h, fun i _ h => h, fun i => ⟨rfl, rfl, rfl, rfl, hsane i⟩⟩
        | removeDefaults j =>
          obtain ⟨a, b, _⟩ := runMicro_removeDefaults E j q
          obtain ⟨s1, s2, s3, s4, s5⟩ := strip_spec E.J E.H hH (q.els j) (hsane j)
          -- a mate of `j` was already unchecked
          have hb : ∀ i, i ≠ j → ((runMicro E (.removeDefaults j) q).els i).checkedness = (q.els i).checkedness := by
            intro i hij
            rcases b i hij with h | ⟨h1, h2⟩
            · rw [h]
            · rw [h2]; simp only [Bool.and_eq_true] at h1
              rw [removeValue_checkedness] at h1
              rw [hok j i (Ne.symm hij) h1.2 h1.1]; rfl
          have hform : ∀ i, i ≠ j → ((runMicro E (.removeDefaults j) q).els i).attrs = (q.els i).attrs ∧
              ((runMicro E (.removeDefaults j) q).els i).val E.H = (q.els i).val E.H ∧
              ((runMicro E (.removeDefaults j) q).els i).type = (q.els i).type ∧
              ((runMicro E (.removeDefaults j) q).els i).value = (q.els i).value := by
            intro i hij
            rcases b i hij with h | ⟨_, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
          have hattr : ∀ i, i ≠ j → ∀ n, ((runMicro E (.removeDefaults j) q).els i).attr n = (q.els i).attr n := by
            intro i hij n; unfold El.attr; rw [(hform i hij).1]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i h; cases h; rw [a]; exact s1
          · intro i ho h; cases h; rw [a, s2]; simp [ho]
          · intro i h
            by_cases hij : i = j
            · subst hij; rw [a]; exact s1
            · rw [hattr i hij]; exact h
          · intro i ho h
            by_cases hij : i = j
            · subst hij; rw [a, s2]; simp [ho]
            · rw [hattr i hij]; exact h
          · intro i
            by_cases hij : i = j
            · subst hij; rw [a]
              refine ⟨s3, s4, s5, strip_name E.H _, ?_⟩
              intro s hsv
              rw [s5]
              have hval : (strip E.H (q.els i)).value = some s := hsv
              have hrv : (strip E.H (q.els i)).value = (removeValueAttr E.H (q.els i)).value := by
                unfold strip; dsimp only; split <;> rfl
              rw [hrv] at hval
              unfold removeValueAttr at hval
              split at hval
              · unfold El.setVal at hval
                split at hval
                · simp only [Option.some.injEq] at hval; subst hval; exact hH.san_idem _ _
                · exact hsane i s hval
              · exact hsane i s hval
            · obtain ⟨_, f2, f3, f4⟩ := hform i hij
              exact ⟨f2, hb i hij, f3, hattr i hij _, fun s hsv => by rw [f3]; rw [f4] at hsv; exact hsane i s hsv⟩
      obtain ⟨o1, o2, o3, o4, o5⟩ := hone
      have hown : ∀ i, ((runMicro E m q).els i).ownValue = (q.els i).ownValue := by
        intro i; unfold El.ownValue; rw [(o5 i).2.2.1]
      obtain ⟨i1, i2, i3⟩ := ih (runMicro E m q)
        (radioOk_congr hok (fun i => (o5 i).2.2.1) (fun i => (o5 i).2.2.2.1) (fun i => (o5 i).2.1)) (fun i => (o5 i).2.2.2.2)
      refine ⟨fun i h => ?_, fun i ho h => ?_, fun i => ?_⟩
      · apply i1
        rcases h with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact .inr (o1 i h)
          · exact .inl h
        · exact .inr (o3 i h)
      · apply i2 i (by rw [hown]; exact ho)
        rcases h with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact .inr (o2 i ho h)
          · exact .inl h
        · exact .inr (o4 i ho h)
      · obtain ⟨a, b, c⟩ := i3 i
        exact ⟨by rw [a]; exact (o5 i).1, by rw [b]; exact (o5 i).2.1, by rw [c]; exact (o5 i).2.2.1⟩
  unfold drain
  rw [ite_eq_right (by simp [he])]
  simp only [memo_eq]
  obtain ⟨a, b, c⟩ := key p.micro { p with micro := [] } ho hs
  exact ⟨fun i h => ⟨a i (.inl h), fun ho => b i ho (.inl h)⟩, c⟩

omit [DecidableEq V] in
/-- The setup of `bind:value`, `bind:checked` or `bind:group` on an input in hydration queues the removal
    (bind.hydrate.remove-defaults). -/
theorem setups_queue {E : Env V} {i : Nat} (hi : i < E.n) (p : Page V) (hr : (E.ctl i).removes (p.els i).type = true)
    (he : (setups E true p E.n).error = none) : .removeDefaults i ∈ (setups E true p E.n).micro := by
  have hty : ∀ j (q : Page V), q.error = none → ((setup E true j q).els i).type = (q.els i).type := by
    intro j q hq; rw [setup_eq E true j q hq]; unfold runEffect; rw [effect_type]; simp
  have hmono : ∀ j (q : Page V) m, q.error = none → m ∈ q.micro → m ∈ (setup E true j q).micro := by
    intro j q m hq hm'
    rw [setup_eq E true j q hq]
    have h1 : m ∈ (setupPre E true j q).micro := by
      unfold setupPre; dsimp only
      split <;> split <;> simp [hm']
    unfold runEffect effectBody; dsimp only
    split
    · split <;> exact h1
    · exact h1
    · split
      · exact List.mem_append_left _ h1
      · exact h1
    · exact h1
    · split
      · exact h1
      · simpa [setEl] using h1
      · exact h1
    · exact h1
  refine setups_at E true (fun q => (q.els i).type = (p.els i).type) (fun q => .removeDefaults i ∈ q.micro) i hi
    (fun j q _ _ hq h => by rw [hty j q hq]; exact h) (fun q hq h => ?_) (fun j q _ _ hq h => hmono j q _ hq h) p rfl he
  rw [setup_eq E true i q hq]
  have h1 : .removeDefaults i ∈ (setupPre E true i q).micro := by
    unfold setupPre; dsimp only
    rw [show (true && (E.ctl i).removes (q.els i).type) = true by rw [h]; simpa using hr]
    simp only [ite_true]
    split <;> simp
  unfold runEffect effectBody; dsimp only
  split
  · split <;> exact h1
  · exact h1
  · split
    · exact List.mem_append_left _ h1
    · exact h1
  · exact h1
  · split
    · exact h1
    · simpa [setEl] using h1
    · exact h1
  · exact h1

/-- **Hydration removes the default attributes** (bind.hydrate.remove-defaults). In a hydrated page of any elements, let `i` be
    an input with `bind:value`, `bind:checked` or `bind:group` and without a `defaultValue` or `defaultChecked` attribute.
    After the microtasks of hydration it has no `checked` attribute, and no `value` attribute if its value property is a state
    of its own; the value property and the checked property of every element are what they were before these microtasks. -/
theorem hydrate_removes {E : Env V} (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n) (p : Page V)
    (hr : (E.ctl i).removes (p.els i).type = true) :
    let q := mount E true p
    q.error = none → RadioOk q → (∀ j, Sane E.H (q.els j)) →
      ((drain E q).els i).attr "checked" = none ∧ ((q.els i).ownValue = true → ((drain E q).els i).attr "value" = none) ∧
      ∀ j, ((drain E q).els j).val E.H = (q.els j).val E.H ∧ ((drain E q).els j).checkedness = (q.els j).checkedness := by
  intro q he ho hs
  have hse : (setups E true p E.n).error = none := flush_error_none E _ he
  have hq : .removeDefaults i ∈ q.micro := by
    show _ ∈ (flush E _).micro
    rw [flush_micro E _ _ rfl]; exact setups_queue hi p hr hse
  obtain ⟨a, b⟩ := drain_removes hH q he ho hs
  exact ⟨(a i hq).1, (a i hq).2, fun j => ⟨(b j).1, (b j).2.1⟩⟩

end

end SvelteRender.Pkg11Bindings05
