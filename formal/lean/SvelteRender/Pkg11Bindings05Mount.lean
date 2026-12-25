/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: statements about the mount, the hydration and one change of a whole
  page whose hypotheses are only about the page before it.

  * `mount_bound`, `mount_replaces`: a bound value that is neither undefined nor null is kept, and replaces the value and
    the children that the element had (bind.value.textarea).
  * `children_change`: what an assignment does to the content of an element with static expression tags
    (bind.content.children-static).
  * `mount_radio_sane`, `hydrated_removes`, `strip_server_checked` (bind.hydrate.remove-defaults).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.Pkg11Bindings05Content
import SvelteRender.Pkg11Bindings05Group

namespace SvelteRender.Pkg11Bindings05

open SvelteRender.BindEvents

variable {V : Type}

/-! ## bind.value.textarea: the bound value at the mount -/

theorem shown_congr {J : JsOps V} {H : Host V} {v : V} {e e' : El V} (h : Shown J H v e) (ht : e'.type = e.type)
    (hv : e'.val H = e.val H) : Shown J H v e' := by
  unfold Shown El.numLike at h ⊢
  rw [ht, hv]; exact h

section
variable [DecidableEq V]

/-- **A bound value is kept when the binding is set up** (bind.value.textarea, bind.value.default-value). In a page of any
    elements, mounted or hydrated, let `i` have `bind:value` and a variable that no other element binds, whose value `v` is
    neither undefined nor null and has the String `t`. If the page is hydrated, let the user not have changed the input. Then
    after the mount and a tick the variable is still `v`, whatever value or children the element had, and the element
    shows it, with a sanitized value. -/
theorem mount_bound {E : Env V} (hH : HLaws E.J E.H) (h : Bool) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .value) (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (hm : p.micro = []) (hrs : p.resync = []) {T A} (hb : Base E.H T A (p.els i))
    (hu : ∀ σ, (p.els i).content.update E.J (E.ctl i).frozen σ = (p.els i).content)
    (hd : h = true → (p.els i).dflt = (p.els i).val E.H)
    (hn : E.J.nullish (p.vars (E.ctl i).var) = false) {t : String} (ht : textOf E.J .string (p.vars (E.ctl i).var) = some t) :
    let q := tick E (mount E h p)
    q.error = none → q.vars (E.ctl i).var = p.vars (E.ctl i).var ∧ Shown E.J E.H (p.vars (E.ctl i).var) (q.els i) ∧
      (q.els i).type = T ∧ E.H.san T ((q.els i).val E.H) = (q.els i).val E.H := by
  intro q hdone
  have hex : ∃ e', valueEffect E.J E.H E.dev (p.vars (E.ctl i).var) (p.els i) = .ok e' := by
    unfold valueEffect
    rw [ite_eq_right (by simp [(own_not_checkbox hb.own).1])]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · simp [outText, hn, ht]
  obtain ⟨e', he'⟩ := hex
  have hform : e' = p.els i ∨ ∃ s, e' = (p.els i).setVal E.H s := by
    rcases valueEffect_ok he' with ⟨h1, _⟩ | ⟨s, _, h1⟩
    · exact .inl h1
    · exact .inr ⟨s, h1⟩
  have hb' : Base E.H T A e' := by
    rcases hform with h1 | ⟨s, h1⟩ <;> rw [h1]
    · exact hb
    · exact hb.setVal hH s
  have hct : e'.content = (p.els i).content := by
    rcases hform with h1 | ⟨s, h1⟩ <;> rw [h1]
    unfold El.setVal; split <;> rfl
  obtain ⟨h1, h2⟩ := sole_mount (W := fun v => v = p.vars (E.ctl i).var) (e' := e') h hi hsole (by simp [hk]) p hm hrs
    (own_not_checkbox hb.own).2 (by rw [hb'.type, hb.type]) (by rw [hct]; exact hu) (fun r he h1 h2 => by
      have hs : setupValue E h i r = none := by
        simp only [setupValue, hk, h1, h2, valueSetup]
        cases h with
        | true => simp [hd rfl, hn]
        | false => simp [hn]
      have hv := (setupPre_vars_none E h i r hs).1
      refine ⟨?_, ?_, setup_dirty_self E h i r he (by simp [hk])⟩
      · rw [setup_eq E h i r he]; unfold runEffect effectBody
        simp only [hk, setupPre_els, h1, hv, h2, he', setEl, upd_same]
      · rw [setup_eq E h i r he]; unfold runEffect
        rw [(effect_vars_kind E h i _ (by simp [hk])).1]; show (setupPre E h i r).vars _ = _
        rw [hv, h2]) hdone
  refine ⟨h2, ?_⟩
  have hsh := valueEffect_shown hb.own he'
  have hsan := val_dflt_san E.J E.H hH _ hb'.sane hb'.own
  rw [hb'.type] at hsan
  show Shown _ _ _ ((tick E (mount E h p)).els i) ∧ ((tick E (mount E h p)).els i).type = T ∧
    E.H.san T (((tick E (mount E h p)).els i).val E.H) = ((tick E (mount E h p)).els i).val E.H
  rw [h1]; unfold settledEl; split
  · obtain ⟨_, _, s3, _, s5⟩ := strip_spec E.J E.H hH e' hb'.sane
    exact ⟨shown_congr hsh s5 s3, by rw [s5, hb'.type], by rw [s3]; exact hsan⟩
  · exact ⟨hsh, hb'.type, hsan⟩

/-- **A bound value replaces the children of a `textarea`** (bind.value.textarea). In a page of any elements, mounted or
    hydrated, let `i` be a `textarea` with `bind:value`, whatever its children, and let its variable, which no other element
    binds, have a value that is neither undefined nor null, with the String `t`; if the page is hydrated, let the user not
    have changed it. After the mount and a tick the variable is unchanged, and the value property is `t` with the line
    breaks of a `textarea`: the children are not assigned. -/
theorem mount_replaces {E : Env V} (hJ : JLaws E.J) (hH : HLaws E.J E.H) (h : Bool) {i : Nat} (hi : i < E.n)
    (hk : (E.ctl i).kind = .value) (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (hm : p.micro = []) (hrs : p.resync = []) {A} (hb : Base E.H "textarea" A (p.els i))
    (hd : h = true → (p.els i).dflt = (p.els i).val E.H)
    (hn : E.J.nullish (p.vars (E.ctl i).var) = false) {t : String} (ht : textOf E.J .string (p.vars (E.ctl i).var) = some t) :
    let q := tick E (mount E h p)
    q.error = none → q.vars (E.ctl i).var = p.vars (E.ctl i).var ∧ (q.els i).val E.H = E.H.san "textarea" t := by
  intro q hdone
  obtain ⟨d, hdom⟩ := hb.dom hb.type
  have hu : ∀ σ, (p.els i).content.update E.J (E.ctl i).frozen σ = (p.els i).content := fun σ => by rw [hdom]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := mount_bound hH h hi hk hsole p hm hrs hb hu hd hn ht hdone
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨s, s1, s2⟩ | ⟨s1, _⟩ | ⟨s1, _⟩ | s1
  · unfold outText at s1; rw [ite_eq_right (by simp [hn]), ht] at s1
    cases s1; rw [h3] at s2; exact s2
  · rw [numLike_iff, h3] at s1; simp at s1
  · rw [h3] at s1; simp at s1
  · have := strict_text E.J hJ s1 .string
    rw [ht] at this; cases this; exact h4.symm

/-! ## bind.content.children-static: one assignment -/

/-- **An assignment and the content of an editable element** (bind.content.children-static). In a page of any elements in which
    no binding effect is scheduled, as after any flush without error (`flush_done`), let `i` have a content binding and a `contenteditable` attribute
    that is valueless or has the static text value `true`, and the children `k` of its template. Let the program assign `v`
    to a variable `b` that no content binding binds, and that it changes. After a flush without error the content comes from
    `k` by exactly one update to the new state of the variables (`Insts.Keeps`): the text of every expression tag that was
    there is the old one, attributes and the choice of branches are those of the new state, and a new branch is created
    with the values of the new state. -/
theorem children_change {E : Env V} {i : Nat} (hi : i < E.n)
    (hf : (∃ q, (E.ctl i).kind = .content q) ∧ ((E.ctl i).ce = .valueless ∨ (E.ctl i).ce = .text "true"))
    (p : Page V) (hd : ∀ j, j < E.n → p.dirty j = false) (k : Insts V) (hc : (p.els i).content = .tmpl k)
    (b : Nat) (hb : ∀ j q, j < E.n → (E.ctl j).kind = .content q → (E.ctl j).var ≠ b) (v : V)
    (hv : E.J.strictEq v (p.vars b) = false) :
    let q := flush E (assignVar E b v p)
    q.error = none → q.vars = upd p.vars b v ∧
      ∃ k', (q.els i).content = .tmpl k' ∧ k.Keeps E.J (upd p.vars b v) k' := by
  intro q he
  have hfr := (frozen_iff (E.ctl i)).mpr hf
  have h0 : assignVar E b v p = { p with vars := upd p.vars b v, stale := true, dirty := fun j => p.dirty j || (decide (j < E.n) && (E.ctl j).var == b) } := by
    unfold assignVar setVar; simp [hv]
  let P : Page V → Prop := fun r => r.vars = upd p.vars b v ∧
    (∀ j q, j < E.n → (E.ctl j).kind = .content q → r.dirty j = false) ∧
    ((r.stale = true ∧ (r.els i).content = .tmpl k) ∨
      (r.stale = false ∧ (r.els i).content = .tmpl (k.update E.J true (upd p.vars b v))))
  have hP : P q := by
    refine flushLoop_inv E P (fun r _ hst hr => ?_) (fun j r _ hst hj hdj hr => ?_) (fun r x hr => hr) _ _ ?_
    · obtain ⟨r1, r2, r3⟩ := hr
      refine ⟨r1, r2, .inr ⟨rfl, ?_⟩⟩
      rcases r3 with ⟨_, r3⟩ | ⟨r3, _⟩
      · unfold updateContents; simp only [hi, ite_true, r3, hfr, r1, Content.update]
      · rw [hst] at r3; cases r3
    · obtain ⟨r1, r2, r3⟩ := hr
      have hnc : ∀ q, (E.ctl j).kind ≠ .content q := fun q hq => by rw [r2 j q hj hq] at hdj; cases hdj
      have hvk := effect_vars_kind E false j { r with dirty := upd r.dirty j false } hnc
      have hct : ((runEffect E false j r).els i).content = (r.els i).content := by
        by_cases hij : j = i
        · subst hij; obtain ⟨⟨q, hq⟩, _⟩ := hf; exact absurd hq (hnc q)
        · exact (effect_content_other E false i j hij r).1
      refine ⟨?_, fun l q hl hq => ?_, ?_⟩
      · unfold runEffect; rw [hvk.1]; exact r1
      · unfold runEffect; rw [hvk.2.1]
        have : l ≠ j := fun h => hnc q (h ▸ hq)
        simp [this, r2 l q hl hq]
      · rw [hct]
        have : (runEffect E false j r).stale = r.stale := by unfold runEffect; rw [hvk.2.2.1]
        rw [this]; exact r3
    · rw [h0]
      exact ⟨rfl, fun j q hj hq => by simp [hd j hj, hb j q hj hq], .inl ⟨rfl, hc⟩⟩
  obtain ⟨p1, _, p3⟩ := hP
  refine ⟨p1, ?_⟩
  rcases p3 with ⟨p3, _⟩ | ⟨_, p3⟩
  · have := (flush_done E _ he).1
    rw [show q.stale = false from this] at p3; cases p3
  · exact ⟨_, p3, update_keeps E.J _ k⟩

/-! ## bind.hydrate.remove-defaults: from the page before the hydration -/

omit [DecidableEq V] in
theorem radioOk_setChecked (i : Nat) (c : Bool) (p : Page V) (h : RadioOk p) : RadioOk (setChecked i c p) := by
  have hf : ∀ j, ((setChecked i c p).els j).type = (p.els j).type ∧ ((setChecked i c p).els j).attr "name" = (p.els j).attr "name" := by
    intro j; rcases setChecked_form i c p j with h1 | ⟨d, h1⟩ <;> rw [h1] <;> exact ⟨rfl, rfl⟩
  intro a d had hm hc
  rw [mates_congr (hf a).1 (hf a).2 (hf d).1 (hf d).2] at hm
  unfold setChecked at hc ⊢; dsimp only at hc ⊢
  by_cases ha : a = i
  · subst ha
    have hd : d ≠ a := Ne.symm had
    simp only [ite_true] at hc
    have hc : c = true := hc
    simp [hd, hc, hm, El.checkedness]
  · by_cases hd : d = i
    · subst hd
      simp only [ha, ite_false] at hc
      simp only [ite_true]
      show c = false
      cases c with
      | false => rfl
      | true => simp [mates_symm hm] at hc; cases hc
    · simp only [ha, hd, ite_false] at hc ⊢
      split at hc
      · cases hc
      · split
        · rfl
        · exact h a d had hm hc

omit [DecidableEq V] in
/-- The binding effects keep the radio buttons of the host consistent and the values sanitized. -/
theorem good_effect {E : Env V} (hH : HLaws E.J E.H) (h : Bool) (i : Nat) (p : Page V)
    (hp : RadioOk p ∧ ∀ j, Sane E.H (p.els j)) :
    RadioOk (runEffect E h i p) ∧ ∀ j, Sane E.H ((runEffect E h i p).els j) := by
  have hchk : ∀ c, RadioOk (setChecked i c { p with dirty := upd p.dirty i false }) ∧
      ∀ j, Sane E.H ((setChecked i c { p with dirty := upd p.dirty i false }).els j) := by
    intro c
    refine ⟨radioOk_setChecked i c _ hp.1, fun j => ?_⟩
    rcases setChecked_form i c { p with dirty := upd p.dirty i false } j with h1 | ⟨d, h1⟩ <;> rw [h1] <;> exact hp.2 j
  have hsame : ∀ r : Page V, (∀ j, (r.els j).type = (p.els j).type) → (∀ j, (r.els j).attr "name" = (p.els j).attr "name") →
      (∀ j, (r.els j).checkedness = (p.els j).checkedness) → (∀ j, Sane E.H (r.els j)) →
      RadioOk r ∧ ∀ j, Sane E.H (r.els j) := fun r a c d e => ⟨radioOk_congr hp.1 a c d, e⟩
  -- an element whose state apart from the value, the files and the content is as before
  have hset : ∀ (e : El V) (r : Page V), r.els = upd p.els i e → e.type = (p.els i).type →
      e.attr "name" = (p.els i).attr "name" → e.checkedness = (p.els i).checkedness → Sane E.H e →
      RadioOk r ∧ ∀ j, Sane E.H (r.els j) := by
    intro e r hr h1 h2 h3 h4
    refine hsame r ?_ ?_ ?_ ?_ <;> intro j <;> rw [hr] <;> by_cases hj : j = i
    · subst hj; rw [upd_same]; exact h1
    · rw [upd_other _ _ _ _ hj]
    · subst hj; rw [upd_same]; exact h2
    · rw [upd_other _ _ _ _ hj]
    · subst hj; rw [upd_same]; exact h3
    · rw [upd_other _ _ _ _ hj]
    · subst hj; rw [upd_same]; exact h4
    · rw [upd_other _ _ _ _ hj]; exact hp.2 j
  have hcont : ∀ q v e' w, contentEffect E.J E.H q v (p.els i) = .ok (e', w) → e'.type = (p.els i).type ∧
      e'.attr "name" = (p.els i).attr "name" ∧ e'.checkedness = (p.els i).checkedness ∧ Sane E.H e' := by
    intro q v e' w he
    unfold contentEffect at he
    split at he
    · simp at he; rw [← he.1]; exact ⟨rfl, rfl, rfl, hp.2 i⟩
    · split at he
      · simp at he; rw [← he.1]; exact ⟨rfl, rfl, rfl, hp.2 i⟩
      · split at he
        · simp at he; rw [← he.1]; exact ⟨rfl, rfl, rfl, hp.2 i⟩
        · cases he
  unfold runEffect effectBody; dsimp only
  split
  · split
    · rename_i e' he
      rcases valueEffect_ok he with ⟨r, _⟩ | ⟨s, _, r⟩
      · exact hset e' _ rfl (by rw [r]) (by rw [r]) (by rw [r]) (by rw [r]; exact hp.2 i)
      · have ha := setVal_attr E.H s (p.els i) "name" (by decide)
        have ha' := setVal_attr E.H s (p.els i) "checked" (by decide)
        refine hset e' _ rfl (by rw [r]; simp) (by rw [r]; exact ha) ?_ ?_
        · rw [r]; unfold El.checkedness El.dfltChecked; rw [ha']; unfold El.setVal; split <;> rfl
        · rw [r]; intro x hx; rw [setVal_type]
          unfold El.setVal at hx; split at hx
          · simp only [Option.some.injEq] at hx; rw [← hx]; exact hH.san_idem _ _
          · exact hp.2 i x hx
    · exact hp
  · exact hchk _
  · split
    · exact hp
    · exact hchk _
  · refine hset _ _ rfl ?_ ?_ ?_ ?_ <;> unfold filesEffect <;> split <;> first | rfl | exact hp.2 i
  · split
    · rename_i e' he
      obtain ⟨a, c, d, e⟩ := hcont _ _ _ _ he
      exact hset e' _ rfl a c d e
    · rename_i e' w he
      obtain ⟨a, c, d, e⟩ := hcont _ _ _ _ he
      exact hset e' _ (by rw [setVar_els]; rfl) a c d e
    · exact hp
  · exact hp

/-- The mount and the hydration keep the radio buttons of the host consistent and the values sanitized. -/
theorem mount_radio_sane {E : Env V} (hH : HLaws E.J E.H) (h : Bool) (p : Page V) (ho : RadioOk p)
    (hs : ∀ j, Sane E.H (p.els j)) : RadioOk (mount E h p) ∧ ∀ j, Sane E.H ((mount E h p).els j) := by
  have h1 : RadioOk (setups E h p E.n) ∧ ∀ j, Sane E.H ((setups E h p E.n).els j) := by
    refine setups_inv E h (fun q => RadioOk q ∧ ∀ j, Sane E.H (q.els j)) (fun i q _ he hq => ?_) p ⟨ho, hs⟩ E.n (Nat.le_refl _)
    rw [setup_eq E h i q he]
    exact good_effect hH h i _ (by unfold RadioOk; rw [setupPre_els]; exact hq)
  refine flushLoop_inv E (fun q => RadioOk q ∧ ∀ j, Sane E.H (q.els j)) (fun q _ _ hq => ?_)
    (fun i q _ _ _ _ hq => good_effect hH false i q hq) (fun q x hq => hq) _ _ h1
  have hel : ∀ j, ∃ c, (updateContents E q).els j = { q.els j with content := c } := by
    intro j; unfold updateContents; dsimp only; split
    · exact ⟨_, rfl⟩
    · exact ⟨(q.els j).content, rfl⟩
  refine ⟨radioOk_congr hq.1 (fun j => ?_) (fun j => ?_) (fun j => ?_), fun j => ?_⟩ <;> obtain ⟨c, hc⟩ := hel j <;>
    simp only [hc]
  · rfl
  · rfl
  · exact hq.2 j

/-- **Hydration removes the default attributes** (bind.hydrate.remove-defaults), with hypotheses about the page that the server
    output gives only: at most one radio button of a group of the host is checked, and the values are sanitized, as HTML
    has it. In a page of any elements, let `i` be an input with `bind:value`, `bind:checked` or `bind:group` and without a
    `defaultValue` or `defaultChecked` attribute. After the hydration and its microtasks it has no `checked` attribute, and
    no `value` attribute if its value property is a state of its own; the value property and the checked property of every
    element are what the hydration had left before these microtasks. -/
theorem hydrated_removes {E : Env V} (hH : HLaws E.J E.H) {i : Nat} (hi : i < E.n) (p : Page V)
    (hr : (E.ctl i).removes (p.els i).type = true) (ho : RadioOk p) (hs : ∀ j, Sane E.H (p.els j)) :
    let q := mount E true p
    q.error = none →
      ((drain E q).els i).attr "checked" = none ∧ ((p.els i).ownValue = true → ((drain E q).els i).attr "value" = none) ∧
      ∀ j, ((drain E q).els j).val E.H = (q.els j).val E.H ∧ ((drain E q).els j).checkedness = (q.els j).checkedness := by
  intro q he
  obtain ⟨g1, g2⟩ := mount_radio_sane hH true p ho hs
  obtain ⟨a, c, d⟩ := hydrate_removes hH hi p hr he g1 g2
  refine ⟨a, fun hw => c ?_, d⟩
  have hty : ((mount E true p).els i).type = (p.els i).type := by
    refine flushLoop_inv E (fun q => (q.els i).type = (p.els i).type) (fun q _ _ hq => ?_) (fun j q _ _ _ _ hq => ?_)
      (fun q x hq => hq) _ _ ?_
    · unfold updateContents; dsimp only; split <;> exact hq
    · unfold runEffect; rw [effect_type]; exact hq
    · refine setups_inv E true (fun q => (q.els i).type = (p.els i).type) (fun j q _ hq h => ?_) p rfl E.n (Nat.le_refl _)
      rw [setup_eq E true j q hq]; unfold runEffect; rw [effect_type, setupPre_els]; exact h
  show ((mount E true p).els i).ownValue = true
  unfold El.ownValue at hw ⊢; rw [hty]; exact hw

end

/-- **The attributes of a checkbox or radio button after the removal are those of a client mount**
    (bind.hydrate.remove-defaults): if the template gives the attributes `A` without `checked` and the server added
    `checked`, then every attribute of the element is afterwards as `A` gives it, also a `value` attribute, which such a
    type needs for its value property. So its defaultChecked is false, as after a client mount. -/
theorem strip_server_checked (H : Host V) (e : El V) (A B : List (String × String)) (ho : e.ownValue = false)
    (he : e.attrs = A ++ B) (hA : ∀ a ∈ A, a.1 ≠ "checked") (hB : ∀ b ∈ B, b.1 = "checked") (n : String) :
    (strip H e).attr n = (A.find? (·.1 == n)).map (·.2) := by
  have hBf : ∀ m, m ≠ "checked" → B.find? (·.1 == m) = none := by
    intro m hm; rw [List.find?_eq_none]; intro b hb; simp [hB b hb, Ne.symm hm]
  have hAn : A.find? (·.1 == "checked") = none := by
    rw [List.find?_eq_none]; intro a ha; simp [hA a ha]
  have hel : ∀ m, m ≠ "checked" → e.attr m = (A.find? (·.1 == m)).map (·.2) := by
    intro m hm; unfold El.attr; rw [he, List.find?_append, hBf m hm]; simp
  have h1 : ∀ m, (removeValueAttr H e).attr m = e.attr m := by
    intro m
    by_cases hm : m = "value"
    · subst hm
      unfold removeValueAttr
      split
      · rename_i hv
        have ho' : ¬ ({ e with attrs := removeAttr "value" e.attrs } : El V).ownValue = true := by
          show ¬ e.ownValue = true; simp [ho]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
        have hval : e.val H = w := by unfold El.val; simp [ho, hw]
        rw [hval, hw]; unfold El.setVal El.attr; rw [ite_eq_right ho']; dsimp only; rw [find_setAttr]; simp
      · rfl
    · exact removeValue_attr H e m hm
  unfold strip; dsimp only
  split
  · rw [attr_removeAttr _ "checked" n _ rfl]
    split
    · rename_i hn; rw [hn, hAn]; rfl
    · rename_i hn; exact (h1 n).trans (hel n hn)
  · rename_i hc
    by_cases hn : n = "checked"
    · rw [hn, hAn]; simpa using hc
    · exact (h1 n).trans (hel n hn)

/-- **What the server adds** (bind.server.checked, bind.server.group, bind.hydrate.remove-defaults): the attributes of an
    element with `bind:checked` or `bind:group` are those of its start tag, with `checked` or without: the hypothesis of
    `strip_server_checked`. -/
theorem serverEl_checked (E : Env V) (σ : Store V) (f : Option V) (c : Ctl V) (t : Tag V)
    (hk : c.kind = .checked ∨ ∃ a b g, c.kind = .group a b g) :
    ∃ B, (serverEl E σ f c t).attrs = t.attrs ++ B ∧ (∀ b ∈ B, b.1 = "checked") ∧ (serverEl E σ f c t).type = t.type := by
  unfold serverEl
  rcases hk with hk | ⟨a, b, g, hk⟩ <;> simp only [hk] <;> split
  · exact ⟨[("checked", "")], rfl, by simp, rfl⟩
  · exact ⟨[], by simp [clientEl, El.fresh], by simp, rfl⟩
  · exact ⟨[("checked", "")], rfl, by simp, rfl⟩
  · exact ⟨[], by simp [clientEl, El.fresh], by simp, rfl⟩

end SvelteRender.Pkg11Bindings05
