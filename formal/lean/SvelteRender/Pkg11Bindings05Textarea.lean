/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: `bind:value` on a `textarea` behaves as on a text input.

  * `twinEnv`: the page in which one type of text input has the value sanitization of a `textarea` (the newline
    normalization).
  * `Twin`: a `textarea` and an input of that type with the same value, and with the text children of the `textarea` as its
    defaultValue.
  * `textarea_as_text` (bind.value.textarea): any run of a page with the `textarea` and of the page with the input in its
    place are the same.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.Pkg11Bindings05Hydrate

namespace SvelteRender.Pkg11Bindings05

open SvelteRender.BindEvents

variable {V : Type}

/-! ## The twin of a textarea -/

/-- The host in which an input of the type `T` has the value sanitization of a `textarea`. -/
def twinHost (H : Host V) (T : String) : Host V := { H with san := fun t s => if t = T then H.san "textarea" s else H.san t s }

/-- The page in that host. -/
def twinEnv (E : Env V) (T : String) : Env V := { E with H := twinHost E.H T }

/-- A type of input that is treated as text: its value is a state of its own, and it is neither number-like nor a date. -/
def TextType (T : String) : Prop :=
  reflectingTypes.contains T = false ∧ T ≠ "textarea" ∧ T ≠ "number" ∧ T ≠ "range" ∧ T ≠ "date"

/-- `e` is a `textarea` and `e'` an input of the type `T` with the same value, whose defaultValue is the text of the children of
    `e`. The attributes are otherwise arbitrary. -/
structure Twin (T : String) (e e' : El V) : Prop where
  type : e.type = "textarea"
  type' : e'.type = T
  content : ∃ d, e.content = .dom d
  content' : ∃ d, e'.content = .dom d
  value : e'.value = e.value
  dflt : e'.dflt = e.dflt
  writes : e'.writes = e.writes

/-- The input with the children as `value` attribute (its defaultValue) is a twin of a new `textarea`. -/
theorem twin_fresh (T : String) (hT : TextType T) (as : List (String × String)) (s : String) :
    Twin T (textareaEl as s : El V) (El.fresh T [("value", s)] (.dom []) none) := by
  refine ⟨rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ?_, rfl⟩
  simp [textareaEl, El.fresh, El.dflt, El.attr, hT.2.1, Content.nodes, textContents, DNode.textContent]

theorem Twin.own {T : String} (hT : TextType T) {e e' : El V} (h : Twin T e e') : e.ownValue = true ∧ e'.ownValue = true := by
  unfold El.ownValue; rw [h.type, h.type', hT.1]; exact ⟨by decide, rfl⟩

theorem Twin.val {T : String} (hT : TextType T) (H : Host V) {e e' : El V} (h : Twin T e e') :
    e'.val (twinHost H T) = e.val H := by
  obtain ⟨h1, h2⟩ := h.own hT
  unfold El.val
  rw [ite_eq_left h1, ite_eq_left h2, h.value, h.dflt, h.type, h.type']
  simp [twinHost]

theorem Twin.conv {T : String} (hT : TextType T) (J : JsOps V) {e e' : El V} (h : Twin T e e') (s : String) :
    e.conv J s = J.str s ∧ e'.conv J s = J.str s := by
  unfold El.conv El.numLike; rw [h.type, h.type']
  simp [hT.2.2.1, hT.2.2.2.1]

theorem Twin.setVal {T : String} (hT : TextType T) (H : Host V) {e e' : El V} (h : Twin T e e') (s : String) :
    Twin T (e.setVal H s) (e'.setVal (twinHost H T) s) := by
  obtain ⟨h1, h2⟩ := h.own hT
  have ht := h.type; have ht' := h.type'
  unfold El.setVal
  rw [ite_eq_left h1, ite_eq_left h2]
  exact ⟨ht, ht', h.content, h.content', by simp [ht, ht', twinHost], h.dflt, by simp [h.writes]⟩

/-- The binding effect does the same to both (sec-bindvalue step 5). -/
theorem Twin.effect {T : String} (hT : TextType T) (J : JsOps V) (H : Host V) (dev : Bool) (v : V) {e e' : El V} (h : Twin T e e') :
    match valueEffect J H dev v e, valueEffect J (twinHost H T) dev v e' with
    | .ok r, .ok r' => Twin T r r'
    | .error x, .error y => x = y
    | _, _ => False := by
  have hr := hT.1
  have hv := h.val hT H
  have h1 : (e.type == "checkbox") = false := by rw [h.type]; decide
  have h2 : (e'.type == "checkbox") = false := by
    rw [h.type']; cases hc : T == "checkbox" with
    | false => rfl
    | true => rw [beq_iff_eq] at hc; subst hc; simp [reflectingTypes] at hr
  have h3 : e.numLike = false := by unfold El.numLike; rw [h.type]; decide
  have h4 : e'.numLike = false := by unfold El.numLike; rw [h.type']; simp [hT.2.2.1, hT.2.2.2.1]
  have h5 : (e.type == "date") = false := by rw [h.type]; decide
  have h6 : (e'.type == "date") = false := by rw [h.type']; simp [hT.2.2.2.2]
  unfold valueEffect
  simp only [h1, h2, h3, h4, h5, h6, hv, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  cases J.strictEq v (J.str (e.val H)) with
  | true => simpa using h
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases outText J v with
    | none => rfl
    | some s => exact h.setVal hT H s

/-! ## Elements of other types -/

theorem other_val {T : String} (H : Host V) {e : El V} (h : e.type ≠ T) : e.val (twinHost H T) = e.val H := by
  unfold El.val; simp [twinHost, h]

theorem other_setVal {T : String} (H : Host V) {e : El V} (h : e.type ≠ T) (s : String) :
    e.setVal (twinHost H T) s = e.setVal H s := by
  unfold El.setVal; simp [twinHost, h]

theorem other_effect {T : String} (J : JsOps V) (H : Host V) (dev : Bool) (v : V) {e : El V} (h : e.type ≠ T) :
    valueEffect J (twinHost H T) dev v e = valueEffect J H dev v e := by
  unfold valueEffect; simp only [other_val H h, other_setVal H h]

theorem other_getProp (H : Host V) (T : String) (q : CProp) (d : List DNode) : getProp (twinHost H T) q d = getProp H q d := by
  cases q <;> rfl

theorem other_content {T : String} (J : JsOps V) (H : Host V) (q : CProp) (v : V) (e : El V) :
    contentEffect J (twinHost H T) q v e = contentEffect J H q v e := by
  have hs : ∀ s, setProp (twinHost H T) q s = setProp H q s := by intro s; cases q <;> rfl
  unfold contentEffect; simp only [other_getProp, hs]

/-! ## Two pages -/

/-- `p'` is the page `p` with a twin in place of the `textarea` `i`; no other element has the type `T`. -/
structure Sim (T : String) (i : Nat) (p p' : Page V) : Prop where
  page : p' = { p with els := p'.els }
  twin : Twin T (p.els i) (p'.els i)
  others : ∀ j, j ≠ i → p'.els j = p.els j ∧ (p.els j).type ≠ T
  micro : p.micro = []

theorem Sim.mk' {T : String} {i : Nat} {p : Page V} {els : Nat → El V} (h1 : Twin T (p.els i) (els i))
    (h2 : ∀ j, j ≠ i → els j = p.els j ∧ (p.els j).type ≠ T) (h3 : p.micro = []) : Sim T i p { p with els := els } :=
  ⟨rfl, h1, h2, h3⟩

theorem Sim.elim {T : String} {i : Nat} {p p' : Page V} (h : Sim T i p p') : ∃ els : Nat → El V, p' = { p with els := els } ∧
    Twin T (p.els i) (els i) ∧ (∀ j, j ≠ i → els j = p.els j ∧ (p.els j).type ≠ T) ∧ p.micro = [] :=
  ⟨p'.els, h.page, h.twin, h.others, h.micro⟩

theorem setVar_twin (E : Env V) (T : String) (b : Nat) (v : V) (p : Page V) (els : Nat → El V) :
    setVar (twinEnv E T) b v { p with els := els } = { setVar E b v p with els := els } := by
  unfold setVar
  show (if E.J.strictEq v (p.vars b) = true then _ else _) = _
  split <;> rfl

theorem sim_setVar (E : Env V) {T : String} {i : Nat} {p p' : Page V} (h : Sim T i p p') (b : Nat) (v : V) :
    Sim T i (setVar E b v p) (setVar (twinEnv E T) b v p') := by
  obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim
  rw [setVar_twin]
  exact Sim.mk' (by simpa using h1) (by simpa using h2) (by simpa using h3)

theorem sim_setEl {T : String} {i : Nat} {p p' : Page V} (h : Sim T i p p') (j : Nat) (e e' : El V)
    (hi : j = i → Twin T e e') (ho : j ≠ i → e' = e ∧ e.type ≠ T) : Sim T i (setEl j e p) (setEl j e' p') := by
  obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim
  refine Sim.mk' (p := setEl j e p) (els := upd els j e') ?_ (fun k hk => ?_) h3
  · by_cases hj : j = i
    · subst hj; simpa [setEl] using hi rfl
    · simpa [setEl, Ne.symm hj] using h1
  · by_cases hkj : k = j
    · subst hkj; simpa [setEl] using ho hk
    · simpa [setEl, hkj] using h2 k hk

theorem sim_setChecked {T : String} (hT : TextType T) {i : Nat} {p p' : Page V} (h : Sim T i p p') (j : Nat) (hj : j ≠ i) (c : Bool) :
    Sim T i (setChecked j c p) (setChecked j c p') := by
  obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim
  have hm : mates (p.els j) (p.els i) = false := by unfold mates; rw [h1.type]; simp
  have hm' : mates (els j) (els i) = false := by
    have : (T == "radio") = false := by
      cases hc : T == "radio" with
      | false => rfl
      | true => rw [beq_iff_eq] at hc; have := hT.1; subst hc; simp [reflectingTypes] at this
    unfold mates; rw [h1.type', this]; simp
  refine Sim.mk' (p := setChecked j c p) (els := (setChecked j c { p with els := els }).els) ?_ (fun k hk => ?_) h3
  · unfold setChecked; dsimp only
    rw [ite_eq_right (Ne.symm hj), ite_eq_right (Ne.symm hj), hm, hm']; simpa using h1
  · obtain ⟨h4, h5⟩ := h2 k hk
    unfold setChecked; dsimp only
    simp only [(h2 j hj).1, h4]
    refine ⟨trivial, ?_⟩
    split
    · exact (h2 j hj).2
    · split
      · exact h5
      · exact h5

theorem sim_error {T : String} {i : Nat} {p p' : Page V} (h : Sim T i p p') (x : Option Err) :
    Sim T i { p with error := x } { p' with error := x } := by
  obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim; exact Sim.mk' h1 h2 h3

theorem sim_effect (E : Env V) {T : String} (hT : TextType T) {i : Nat} (hk : (E.ctl i).kind = .value) {p p' : Page V}
    (h : Sim T i p p') (j : Nat) : Sim T i (runEffect E false j p) (runEffect (twinEnv E T) false j p') := by
  unfold runEffect
  have h0 : Sim T i { p with dirty := upd p.dirty j false } { p' with dirty := upd p'.dirty j false } := by
    obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim; exact Sim.mk' h1 h2 h3
  revert h0
  generalize ({ p with dirty := upd p.dirty j false } : Page V) = q
  generalize ({ p' with dirty := upd p'.dirty j false } : Page V) = q'
  intro h0
  obtain ⟨els, rfl, -, -, -⟩ := h0.elim
  unfold effectBody
  dsimp only [twinEnv]
  by_cases hj : j = i
  · subst hj
    simp only [hk]
    have := h0.twin.effect hT E.J E.H E.dev (q.vars (E.ctl j).var)
    dsimp only at this
    revert this
    cases valueEffect E.J E.H E.dev (q.vars (E.ctl j).var) (q.els j) <;>
      cases valueEffect E.J (twinHost E.H T) E.dev (q.vars (E.ctl j).var) (els j) <;> intro this
    · dsimp only at this ⊢; subst this; exact sim_error h0 _
    · exact this.elim
    · exact this.elim
    · exact sim_setEl h0 j _ _ (fun _ => this) (fun hc => absurd rfl hc)
  · obtain ⟨he, ht⟩ := h0.others j hj
    dsimp only at he
    have htype := fun e' (hv : valueEffect E.J E.H E.dev (q.vars (E.ctl j).var) (q.els j) = .ok e') =>
      show e'.type = (q.els j).type by rcases valueEffect_ok hv with ⟨h', _⟩ | ⟨s, _, h'⟩ <;> subst h' <;> simp
    simp only [he, other_effect E.J E.H E.dev _ ht, other_content E.J E.H]
    cases hkj : (E.ctl j).kind with
    | value =>
      dsimp only
      cases hv : valueEffect E.J E.H E.dev (q.vars (E.ctl j).var) (q.els j) with
      | ok e' => exact sim_setEl h0 j _ _ (fun hc => absurd hc hj) (fun _ => ⟨rfl, by rw [htype e' hv]; exact ht⟩)
      | error x => exact sim_error h0 _
    | checked => exact sim_setChecked hT h0 j hj _
    | group gid box g => exact sim_setChecked hT h0 j hj _
    | files =>
      refine sim_setEl h0 j _ _ (fun hc => absurd hc hj) (fun _ => ⟨rfl, ?_⟩)
      unfold filesEffect; split <;> exact ht
    | content c =>
      dsimp only
      have htc : ∀ e' w, contentEffect E.J E.H c (q.vars (E.ctl j).var) (q.els j) = .ok (e', w) → e'.type = (q.els j).type := by
        intro e' w hv
        unfold contentEffect at hv
        split at hv
        · simp at hv; rw [← hv.1]
        · split at hv
          · simp at hv; rw [← hv.1]
          · split at hv
            · simp at hv; rw [← hv.1]
            · simp at hv
      cases hv : contentEffect E.J E.H c (q.vars (E.ctl j).var) (q.els j) with
      | error x => exact sim_error h0 _
      | ok y =>
        obtain ⟨e', w⟩ := y
        have h9 := sim_setEl h0 j e' e' (fun hc => absurd hc hj) (fun _ => ⟨rfl, by rw [htc e' _ hv]; exact ht⟩)
        cases w with
        | none => exact h9
        | some w => exact sim_setVar E h9 _ _
    | plain => exact h0

theorem setup_client (E : Env V) (i : Nat) (p : Page V) : setup E false i p =
    if p.error.isSome then p else runEffect E false i (match setupValue E false i p with
      | some w => setVar E (E.ctl i).var w p
      | none => p) := by
  unfold setup; simp only [Bool.false_and, Bool.false_eq_true, ite_false]; rfl

theorem sim_setup (E : Env V) {T : String} (hT : TextType T) {i : Nat} (hk : (E.ctl i).kind = .value) {p p' : Page V}
    (h : Sim T i p p') (j : Nat) : Sim T i (setup E false j p) (setup (twinEnv E T) false j p') := by
  rw [setup_client, setup_client]
  have he : p'.error = p.error := by rw [h.page]
  have hvars : p'.vars = p.vars := by rw [h.page]
  rw [he]
  split
  · exact h
  · have hs : setupValue (twinEnv E T) false j p' = setupValue E false j p := by
      obtain ⟨els, rfl, -, -, -⟩ := h.elim
      unfold setupValue
      dsimp only [twinEnv]
      by_cases hj : j = i
      · subst hj
        simp only [hk]
        unfold valueSetup
        have e1 := h.twin.val hT E.H
        have e2 := (h.twin.conv hT E.J ((p.els j).val E.H))
        dsimp only at e1 e2
        rw [e1, e2.1, e2.2]
        simp only [Bool.false_and, Bool.false_or]
      · obtain ⟨h1, h2⟩ := h.others j hj
        dsimp only at h1
        simp only [h1]
        cases hkj : (E.ctl j).kind with
        | value => dsimp only; unfold valueSetup; rw [other_val _ h2]
        | _ => rfl
    rw [hs]
    refine sim_effect E hT hk ?_ j
    split
    · exact sim_setVar E h _ _
    · exact h

theorem sim_setups (E : Env V) {T : String} (hT : TextType T) {i : Nat} (hk : (E.ctl i).kind = .value) {p p' : Page V}
    (h : Sim T i p p') : ∀ k, Sim T i (setups E false p k) (setups (twinEnv E T) false p' k) := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    show Sim T i (memo _ _) (memo _ _); rw [memo_eq, memo_eq]
    exact sim_setup E hT hk ih k

section
variable [DecidableEq V]

theorem sim_update (E : Env V) {T : String} {i : Nat} {p p' : Page V} (h : Sim T i p p') :
    Sim T i (updateContents E p) (updateContents (twinEnv E T) p') := by
  obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim
  refine Sim.mk' (p := updateContents E p) (els := (updateContents (twinEnv E T) { p with els := els }).els) ?_ (fun j hj => ?_) h3
  · obtain ⟨d, hd⟩ := h1.content
    obtain ⟨d', hd'⟩ := h1.content'
    unfold updateContents; dsimp only
    show Twin T (if i < E.n then _ else _) (if i < E.n then _ else _)
    split
    · refine ⟨h1.type, h1.type', ⟨d, by dsimp only; rw [hd]; rfl⟩, ⟨d', by dsimp only; rw [hd']; rfl⟩, h1.value, ?_, h1.writes⟩
      have a := h1.dflt
      have e1 : ({ p.els i with content := (p.els i).content.update E.J (E.ctl i).frozen p.vars } : El V) = p.els i := by
        rw [hd]; show ({ p.els i with content := .dom d } : El V) = _; rw [← hd]
      have e2 : ({ els i with content := (els i).content.update E.J (E.ctl i).frozen p.vars } : El V) = els i := by
        rw [hd']; show ({ els i with content := .dom d' } : El V) = _; rw [← hd']
      rw [e1]
      exact (congrArg El.dflt e2).trans a
    · exact h1
  · obtain ⟨a, b⟩ := h2 j hj
    unfold updateContents; dsimp only
    show (if j < E.n then _ else _) = (if j < E.n then _ else _) ∧ (if j < E.n then _ else _ : El V).type ≠ T
    rw [a]
    split
    · exact ⟨rfl, b⟩
    · exact ⟨rfl, b⟩

theorem sim_flushLoop (E : Env V) {T : String} (hT : TextType T) {i : Nat} (hk : (E.ctl i).kind = .value) :
    ∀ (fuel : Nat) (p p' : Page V), Sim T i p p' → Sim T i (flushLoop E fuel p) (flushLoop (twinEnv E T) fuel p') := by
  intro fuel
  have hf : ∀ (p : Page V) (els : Nat → El V), firstDirty (twinEnv E T) { p with els := els } = firstDirty E p := fun _ _ => rfl
  induction fuel with
  | zero =>
    intro p p' h
    obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim
    unfold flushLoop
    rw [hf p els]
    dsimp only
    split
    · exact Sim.mk' (p := { p with error := some .depth }) h1 h2 h3
    · exact h
  | succ k ih =>
    intro p p' h
    obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim
    unfold flushLoop
    simp only [memo_eq]
    rw [hf p els]
    split
    · exact h
    · split
      · exact ih _ _ (sim_update E h)
      · cases firstDirty E p with
        | some j => exact ih _ _ (sim_effect E hT hk h _)
        | none => exact h

theorem sim_flush (E : Env V) {T : String} (hT : TextType T) {i : Nat} (hk : (E.ctl i).kind = .value) {p p' : Page V}
    (h : Sim T i p p') : Sim T i (flush E p) (flush (twinEnv E T) p') := sim_flushLoop E hT hk _ p p' h

omit [DecidableEq V] in
theorem drain_nil (E : Env V) (p : Page V) (h : p.micro = []) : drain E p = p := by
  unfold drain; split
  · rfl
  · rw [h]; show ({ p with micro := [] } : Page V) = p; rw [← h]

omit [DecidableEq V] in
theorem sim_resync (E : Env V) {T : String} (hT : TextType T) {i : Nat} {p p' : Page V}
    (h : Sim T i p p') (r : Nat × V) : Sim T i (runResync E r p) (runResync (twinEnv E T) r p') := by
  obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim
  unfold runResync
  dsimp only [twinEnv]
  by_cases hc : E.J.strictEq (p.vars (E.ctl r.1).var) r.2 = true
  · simpa only [hc, ite_true] using h
  · simp only [hc]
    cases outText E.J (p.vars (E.ctl r.1).var) with
    | some s =>
      refine sim_setEl h r.1 _ _ (fun hr => ?_) (fun hr => ?_)
      · rw [hr]; exact h.twin.setVal hT E.H s
      · obtain ⟨a, b⟩ := h2 r.1 hr
        rw [a]; exact ⟨other_setVal E.H b s, by simpa using b⟩
    | none => exact Sim.mk' (p := { p with rejected := p.rejected ++ [.typeError] }) h1 h2 h3

omit [DecidableEq V] in
theorem sim_resyncs (E : Env V) {T : String} (hT : TextType T) {i : Nat} : ∀ (l : List (Nat × V)) (x x' : Page V),
    Sim T i x x' → Sim T i (l.foldl (fun q r => runResync E r q) x) (l.foldl (fun q r => runResync (twinEnv E T) r q) x') := by
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons r l ih => intro x x' h; exact ih _ _ (sim_resync E hT h r)

theorem sim_tick (E : Env V) {T : String} (hT : TextType T) {i : Nat} (hk : (E.ctl i).kind = .value) {p p' : Page V}
    (h : Sim T i p p') : Sim T i (tick E p) (tick (twinEnv E T) p') := by
  have hm' : p'.micro = [] := by rw [h.page]; exact h.micro
  unfold tick
  rw [drain_nil E p h.micro, drain_nil _ p' hm']
  have h1 := sim_flush E hT hk h
  revert h1
  generalize flush E p = q
  generalize flush (twinEnv E T) p' = q'
  intro h1
  obtain ⟨els, rfl, a, b, c⟩ := h1.elim
  simp only [memo_eq]
  cases q.error.isSome with
  | true => simpa only [ite_true] using h1
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact sim_resyncs E hT q.resync _ _ (Sim.mk' (p := { q with resync := [] }) a b c)

omit [DecidableEq V] in
theorem sim_listener (E : Env V) {T : String} (hT : TextType T) {i : Nat} (hk : (E.ctl i).kind = .value) {p p' : Page V}
    (h : Sim T i p p') (j : Nat) : Sim T i (listener E j p) (listener (twinEnv E T) j p') := by
  have happ : ∀ {q q' : Page V} (r : Nat × V), Sim T i q q' →
      Sim T i { q with resync := q.resync ++ [r] } { q' with resync := q'.resync ++ [r] } := by
    intro q q' r h
    obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim; exact Sim.mk' h1 h2 h3
  have hrej : ∀ (x : Err), Sim T i { p with rejected := p.rejected ++ [x] } { p' with rejected := p'.rejected ++ [x] } := by
    intro x; obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim; exact Sim.mk' h1 h2 h3
  obtain ⟨els, rfl, h1, h2, h3⟩ := h.elim
  unfold listener
  dsimp only [twinEnv]
  by_cases hj : j = i
  · subst hj
    simp only [hk]
    have e1 : ((p.els j).type == "checkbox") = false := by rw [h1.type]; decide
    have e2 : ((els j).type == "checkbox") = false := by
      rw [h1.type']; cases hc : T == "checkbox" with
      | false => rfl
      | true => rw [beq_iff_eq] at hc; have := hT.1; subst hc; simp [reflectingTypes] at this
    simp only [e1, e2, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [h1.val hT E.H, (h1.conv hT E.J _).1, (h1.conv hT E.J _).2]
    exact happ _ (sim_setVar E h _ _)
  · obtain ⟨he, ht⟩ := h2 j hj
    simp only [he]
    cases hkj : (E.ctl j).kind with
    | value =>
      dsimp only
      cases (E.dev && (p.els j).type == "checkbox") with
      | true => exact hrej _
      | false =>
        rw [other_val E.H ht]
        exact happ _ (sim_setVar E h _ _)
    | checked => exact sim_setVar E h _ _
    | group gid box g =>
      dsimp only
      have hmem : ∀ k, k ∈ E.members gid → k ≠ i := by
        intro k hkm hki
        unfold Env.members at hkm
        rw [hki] at hkm; simp [hk] at hkm
      have hcv : (twinEnv E T).changeValue els j gid box g = E.changeValue p.els j gid box g := by
        have hf : (E.members gid).filter (fun k => (els k).checkedness) = (E.members gid).filter (fun k => (p.els k).checkedness) :=
          List.filter_congr (fun k hkm => by rw [(h2 k (hmem k hkm)).1])
        have hm : (twinEnv E T).members gid = E.members gid := rfl
        have hgv : (twinEnv E T).gv = E.gv := rfl
        have hJ : (twinEnv E T).J = E.J := rfl
        unfold Env.changeValue
        simp only [he, hm, hf, hgv, hJ]
      have := sim_setVar E h (E.ctl j).var (E.changeValue p.els j gid box g)
      rw [← hcv] at this ⊢; exact this
    | files => dsimp only; cases (p.els j).files <;> exact sim_setVar E h _ _
    | content c =>
      dsimp only
      rw [other_getProp]
      exact sim_setVar E h _ _
    | plain => exact h

/-- The steps under which the two pages are compared: any step, except that the `textarea` is only edited in its value, and that
    no type is changed to that of the twin. -/
def TwinStep (T : String) (i : Nat) : Step V → Prop
  | .user _ (.value _) | .silent _ (.value _) => True
  | .user j (.type t) | .silent j (.type t) => j ≠ i ∧ t ≠ T
  | .user j _ | .silent j _ => j ≠ i
  | _ => True

omit [DecidableEq V] in
theorem sim_edit (H : Host V) {T : String} (hT : TextType T) {i : Nat} {p p' : Page V} (h : Sim T i p p') (j : Nat) (x : Edit V)
    (hx : (∃ s, x = .value s) ∨ (j ≠ i ∧ x ≠ .type T)) : Sim T i (edit H j p x) (edit (twinHost H T) j p' x) := by
  by_cases hj : j = i
  · subst hj
    obtain ⟨s, rfl⟩ : ∃ s, x = .value s := hx.resolve_right (fun hc => hc.1 rfl)
    unfold edit; dsimp only
    obtain ⟨o1, o2⟩ := h.twin.own hT
    rw [ite_eq_left o1, ite_eq_left o2]
    refine sim_setEl h j _ _ (fun _ => ?_) (fun hc => absurd rfl hc)
    exact ⟨h.twin.type, h.twin.type', h.twin.content, h.twin.content', by simp [h.twin.type, h.twin.type', twinHost], h.twin.dflt,
      h.twin.writes⟩
  · obtain ⟨he, ht⟩ := h.others j hj
    have hs : ∀ s, (twinHost H T).san (p.els j).type s = H.san (p.els j).type s := by intro s; simp [twinHost, ht]
    cases x with
    | value s =>
      unfold edit; dsimp only; rw [he, hs]
      exact sim_setEl h j _ _ (fun hc => absurd hc hj) (fun _ => ⟨rfl, by split <;> exact ht⟩)
    | partialDate s =>
      unfold edit; dsimp only; rw [he, hs]
      exact sim_setEl h j _ _ (fun hc => absurd hc hj) (fun _ => ⟨rfl, ht⟩)
    | checked c => exact sim_setChecked hT h j hj c
    | files f =>
      unfold edit; dsimp only; rw [he]
      exact sim_setEl h j _ _ (fun hc => absurd hc hj) (fun _ => ⟨rfl, ht⟩)
    | content d =>
      unfold edit; dsimp only; rw [he]
      exact sim_setEl h j _ _ (fun hc => absurd hc hj) (fun _ => ⟨rfl, ht⟩)
    | type t =>
      have htT : t ≠ T := by
        rcases hx with ⟨s, hc⟩ | ⟨_, hc⟩
        · cases hc
        · exact fun h => hc (by rw [h])
      have hst : ∀ s, (twinHost H T).san t s = H.san t s := by intro s; simp [twinHost, htT]
      have : (p.els j).setType (twinHost H T) t = (p.els j).setType H t := by
        unfold El.setType; simp only [other_val H ht, hst]
      unfold edit; dsimp only; rw [he, this]
      refine sim_setEl h j _ _ (fun hc => absurd hc hj) (fun _ => ⟨rfl, ?_⟩)
      unfold El.setType; split
      · split <;> exact htT
      · exact htT

theorem sim_step (E : Env V) {T : String} (hT : TextType T) {i : Nat} (hk : (E.ctl i).kind = .value) {p p' : Page V}
    (h : Sim T i p p') (s : Step V) (hs : TwinStep T i s) : Sim T i (step E p s) (step (twinEnv E T) p' s) := by
  have he : p'.error = p.error := by rw [h.page]
  have hed : ∀ (j : Nat) (x : Edit V), TwinStep T i (.user j x) → (∃ s, x = .value s) ∨ (j ≠ i ∧ x ≠ .type T) := by
    intro j x hx
    cases x with
    | value s => exact .inl ⟨s, rfl⟩
    | type t => exact .inr ⟨hx.1, fun hc => hx.2 (by cases hc; rfl)⟩
    | _ => exact .inr ⟨hx, by simp⟩
  unfold step
  rw [memo_eq, memo_eq]
  cases s with
  | assign b v =>
    dsimp only; rw [he]; split
    · exact h
    · have := sim_setVar E h b v
      obtain ⟨els, h0, h1, h2, h3⟩ := this.elim
      have hsets : p'.sets = p.sets := by rw [h.page]
      unfold assignVar; rw [h0, hsets]
      exact Sim.mk' h1 h2 h3
  | user j x =>
    dsimp only; rw [he]
    show Sim T i _ (if p.error.isSome = true ∨ E.n ≤ j then _ else _)
    split
    · exact h
    · exact sim_listener E hT hk (sim_edit E.H hT h j x (hed j x hs)) j
  | silent j x =>
    dsimp only; rw [he]
    show Sim T i _ (if p.error.isSome = true ∨ E.n ≤ j then _ else _)
    split
    · exact h
    · exact sim_edit E.H hT h j x (hed j x (by cases x <;> exact hs))
  | flush => exact sim_flush E hT hk h
  | tick => exact sim_tick E hT hk h

/-- **`bind:value` on a `textarea` behaves as on a text input** (bind.value.textarea). In a page of any elements with a
    `textarea` `i` with `bind:value`, replace it by an input `e'` of a text type whose defaultValue is the text of the children,
    with the same binding, and whose value sanitization is the newline normalization of a `textarea`. Mount both pages and run
    the same steps: assignments, edits of the value with their `input` events, flushes and ticks, and any steps of the other
    elements. Then the variables, the calls of [[Set]], the errors, the other elements, and the value property and what has been
    written to it are the same in both. -/
theorem textarea_as_text (E : Env V) {T : String} (hT : TextType T) {i : Nat} (hk : (E.ctl i).kind = .value) (p : Page V)
    (e' : El V) (hm : p.micro = []) (ht : Twin T (p.els i) e') (ho : ∀ j, j ≠ i → (p.els j).type ≠ T) (l : List (Step V))
    (hl : ∀ s ∈ l, TwinStep T i s) :
    let q := run E (mount E false p) l
    let q' := run (twinEnv E T) (mount (twinEnv E T) false (setEl i e' p)) l
    q'.vars = q.vars ∧ q'.sets = q.sets ∧ q'.error = q.error ∧ q'.rejected = q.rejected ∧
      (q'.els i).val (twinHost E.H T) = (q.els i).val E.H ∧ (q'.els i).writes = (q.els i).writes ∧
      ∀ j, j ≠ i → q'.els j = q.els j := by
  intro q q'
  have h0 : Sim T i p (setEl i e' p) :=
    Sim.mk' (els := upd p.els i e') (by simpa using ht) (fun j hj => ⟨by simp [hj], ho j hj⟩) hm
  have h1 : Sim T i (mount E false p) (mount (twinEnv E T) false (setEl i e' p)) :=
    sim_flush E hT hk (sim_setups E hT hk h0 E.n)
  have h2 : ∀ (l : List (Step V)) (x x' : Page V), (∀ s ∈ l, TwinStep T i s) → Sim T i x x' →
      Sim T i (run E x l) (run (twinEnv E T) x' l) := by
    intro l
    induction l with
    | nil => exact fun _ _ _ h => h
    | cons s l ih => intro x x' hl h; exact ih _ _ (fun s hs => hl s (by simp [hs])) (sim_step E hT hk h s (hl s (by simp)))
  have h3 : Sim T i q q' := h2 l _ _ hl h1
  refine ⟨by rw [h3.page], by rw [h3.page], by rw [h3.page], by rw [h3.page], h3.twin.val hT E.H, h3.twin.writes,
    fun j hj => (h3.others j hj).1⟩

end

end SvelteRender.Pkg11Bindings05
