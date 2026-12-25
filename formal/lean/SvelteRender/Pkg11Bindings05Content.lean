/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: the content bindings.

  * `textOf_default`, `setProp_textContent`: the String that is written, and how it is inserted.
  * `content_effect_set`, `content_effect_nullish`: one run of the binding effect.
  * `content_flush`, `content_change`, `content_mount` (bind.content.set) and `nullish_flush`, `nullish_change`,
    `nullish_mount` (bind.content.nullish): the content and the variable after a flush of a whole page, after an
    assignment, and after the mount.
  * `Insts.Ok`, `Insts.Keeps`, `update_keeps`, `children_static` (bind.content.children-static).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.Pkg11Bindings05Hydrate

namespace SvelteRender.Pkg11Bindings05

open SvelteRender.BindEvents

variable {V : Type}

/-! ## The String that is written -/

/-- **`value + ""` tries `valueOf` before `toString`** (bind.content.set): for an object without `@@toPrimitive`, the String
    is that of the primitive result of `valueOf`; if `valueOf` is not callable or gives an object, it is that of the
    result of `toString`. With the preferred type String (the `value` setter) a primitive result of `toString` comes
    first. -/
theorem textOf_default (J : JsOps V) (v r : V) (ho : J.isObject v = true) (hx : J.exotic v = none)
    (hr : J.isObject r = false) :
    (J.method v .valueOf = some r → textOf J .default v = J.primString r) ∧
      ((∀ x, J.method v .valueOf = some x → J.isObject x = true) → J.method v .toString = some r →
        textOf J .default v = J.primString r) ∧
      (J.method v .toString = some r → textOf J .string v = J.primString r) := by
  unfold textOf toPrimitive
  simp only [ho, hx, Bool.not_true, Bool.false_eq_true, ite_false, methodOrder]
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · simp [List.findSome?, h, hr]
  · cases hv : J.method v .valueOf with
    | none => simp [List.findSome?, hv, h2, hr]
    | some x => simp [List.findSome?, hv, h1 x hv, h2, hr]
  · simp [List.findSome?, h, hr]

/-- The String is parsed as HTML for `innerHTML`; for `textContent` it is inserted as text, so that the property then has
    this value (bind.content.set). -/
theorem setProp_spec (H : Host V) (s : String) :
    setProp H .innerHTML s = H.parse s ∧ setProp H .innerText s = H.textFragment s ∧
      getProp H .textContent (setProp H .textContent s) = s ∧ (∀ n ∈ setProp H .textContent s, n = .text s) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold setProp getProp; dsimp only; split
    · rename_i h; subst h; rfl
    · simp [textContents, DNode.textContent]
  · intro n hn; unfold setProp at hn; dsimp only at hn; split at hn
    · cases hn
    · simpa using hn

/-! ## One run of the binding effect -/

/-- **The binding effect writes a bound value that differs from the property** (bind.content.set): the children are replaced
    by those that the property setter makes from the String of the value, and the bound value is unchanged; if
    `value + ""` throws, the effect throws and changes nothing. -/
theorem content_effect_set (E : Env V) (h : Bool) (i : Nat) (p : Page V) (q : CProp) (hk : (E.ctl i).kind = .content q)
    (hn : E.J.nullish (p.vars (E.ctl i).var) = false)
    (hd : E.J.strictEq (E.J.str (getProp E.H q (p.els i).content.nodes)) (p.vars (E.ctl i).var) = false) :
    (runEffect E h i p).vars = p.vars ∧
      match textOf E.J .default (p.vars (E.ctl i).var) with
      | some s => ((runEffect E h i p).els i).content = .dom (setProp E.H q s) ∧
          ((runEffect E h i p).els i).writes = (p.els i).writes ++ [s] ∧ (runEffect E h i p).error = p.error
      | none => (runEffect E h i p).els = p.els ∧ (runEffect E h i p).error = some .typeError := by
  unfold runEffect effectBody contentEffect
  simp only [hk, hd, hn, Bool.false_eq_true, ite_false]
  cases ht : textOf E.J .default (p.vars (E.ctl i).var) with
  | some s => simp [setEl]
  | none => simp

/-- **The binding effect assigns the property for a nullish bound value** (bind.content.nullish): no element is changed, and
    the call of [[Set]] is that with the current property value. -/
theorem content_effect_nullish {E : Env V} (hJ : JLaws E.J) (h : Bool) (i : Nat) (p : Page V) (q : CProp)
    (hk : (E.ctl i).kind = .content q) (hn : E.J.nullish (p.vars (E.ctl i).var) = true) :
    let w := E.J.str (getProp E.H q (p.els i).content.nodes)
    (runEffect E h i p).els = p.els ∧ (runEffect E h i p).vars (E.ctl i).var = w ∧
      (runEffect E h i p).sets = p.sets ++ [((E.ctl i).var, w)] ∧ (runEffect E h i p).error = p.error := by
  intro w
  have hd : E.J.strictEq w (p.vars (E.ctl i).var) = false := by
    cases hc : E.J.strictEq w (p.vars (E.ctl i).var) with
    | false => rfl
    | true => have := hJ.cong_nullish _ _ hc; rw [nullish_str _ hJ, hn] at this; cases this
  have hself : ∀ (f : Nat → El V), upd f i (f i) = f := by
    intro f; funext j; unfold upd; split
    · rename_i h; rw [h]
    · rfl
  unfold runEffect effectBody contentEffect
  simp only [hk, hn, ite_true]
  rw [ite_eq_right (by simpa using hd)]
  dsimp only
  refine ⟨by simp [setEl, hself], ?_, by simp [setEl, w], by simp [setEl]⟩
  unfold setVar
  rw [ite_eq_right (by simpa [setEl] using hd)]; simp [w]

/-! ## A flush of a page -/

section
variable [DecidableEq V]

/-- The contents that updates of the template reach from `c`. -/
inductive Reach (J : JsOps V) (fr : Bool) (c : Content V) : Content V → Prop where
  | refl : Reach J fr c c
  | step {c'} (h : Reach J fr c c') (σ : Store V) : Reach J fr c (c'.update J fr σ)

theorem reach_dom {J : JsOps V} {fr : Bool} {d : List DNode} {c : Content V} (h : Reach J fr (.dom d) c) : c = .dom d := by
  induction h with
  | refl => rfl
  | step _ _ ih => rw [ih]; rfl

omit [DecidableEq V] in
/-- The effect of another element changes neither the content of `i` nor what has been written to it. -/
theorem effect_content_other (E : Env V) (h : Bool) (i j : Nat) (hj : j ≠ i) (p : Page V) :
    ((runEffect E h j p).els i).content = (p.els i).content ∧ ((runEffect E h j p).els i).writes = (p.els i).writes := by
  unfold runEffect
  rcases effect_other E h j { p with dirty := upd p.dirty j false } i (Ne.symm hj) with h' | ⟨d, h'⟩ <;>
    rw [h'] <;> exact ⟨rfl, rfl⟩

omit [DecidableEq V] in
theorem effect_var_other (E : Env V) (h : Bool) (i j : Nat) (hj : j ≠ i) (hv : (E.ctl j).var ≠ (E.ctl i).var) (p : Page V) :
    (runEffect E h j p).vars (E.ctl i).var = p.vars (E.ctl i).var ∧ (runEffect E h j p).dirty i = p.dirty i := by
  unfold runEffect
  refine ⟨effect_vars_other E h j _ _ hv, ?_⟩
  rw [effect_dirty_other E h j _ i (Ne.symm hv)]; simp [Ne.symm hj]

/-- What the binding has done for the bound value `v`, from the content `c0` with the writes `w0` (bind.content.set): the
    content is that which the setter makes from the String of `v`, written once; or nothing was written, since the property
    was strictly equal to `v`. -/
def Written (E : Env V) (i : Nat) (q : CProp) (c0 : Content V) (w0 : List String) (v : V) (e : El V) : Prop :=
  (∃ s, textOf E.J .default v = some s ∧ e.content = .dom (setProp E.H q s) ∧ e.writes = w0 ++ [s]) ∨
  (∃ c, Reach E.J (E.ctl i).frozen c0 c ∧ E.J.strictEq (E.J.str (getProp E.H q c.nodes)) v = true ∧
    Reach E.J (E.ctl i).frozen c e.content ∧ e.writes = w0)

/-- The state of a content binding with the bound value `v` during a flush. -/
def SetInv (E : Env V) (i : Nat) (q : CProp) (c0 : Content V) (w0 : List String) (v : V) (p : Page V) : Prop :=
  p.error.isSome = true ∨ (p.vars (E.ctl i).var = v ∧
    ((p.dirty i = true ∧ Reach E.J (E.ctl i).frozen c0 (p.els i).content ∧ (p.els i).writes = w0) ∨
      (p.dirty i = false ∧ Written E i q c0 w0 v (p.els i))))

omit [DecidableEq V] in
theorem runEffect_dirty_self (E : Env V) (h : Bool) (i : Nat) (p : Page V)
    (hs : (runEffect E h i p).sets = p.sets) : (runEffect E h i p).dirty i = false := by
  unfold runEffect effectBody at hs ⊢
  dsimp only at hs ⊢
  split
  · split <;> simp [setEl]
  · simp [setChecked]
  · split <;> simp [setChecked]
  · simp [setEl]
  · rename_i q hq
    simp only [hq] at hs
    split
    · simp [setEl]
    · rename_i e' w he; rw [he] at hs; simp [setEl] at hs
    · simp
  · simp

theorem set_self {E : Env V} (h : Bool) {i : Nat} {q : CProp} (hk : (E.ctl i).kind = .content q) {c0 : Content V}
    {w0 : List String} {v : V} (hn : E.J.nullish v = false) (p : Page V) (hv : p.vars (E.ctl i).var = v)
    (hr : Reach E.J (E.ctl i).frozen c0 (p.els i).content) (hw : (p.els i).writes = w0) :
    SetInv E i q c0 w0 v (runEffect E h i p) := by
  cases hd : E.J.strictEq (E.J.str (getProp E.H q (p.els i).content.nodes)) (p.vars (E.ctl i).var) with
  | true =>
    have he : (runEffect E h i p) = setEl i (p.els i) { p with dirty := upd p.dirty i false } := by
      unfold runEffect effectBody contentEffect; simp only [hk, hd, ite_true]
    rw [he]
    exact .inr ⟨hv, .inr ⟨by simp [setEl], .inr ⟨_, hr, by rw [← hv]; exact hd, by simpa [setEl] using .refl, by simpa [setEl] using hw⟩⟩⟩
  | false =>
    obtain ⟨h1, h2⟩ := content_effect_set E h i p q hk (by rw [hv]; exact hn) hd
    cases ht : textOf E.J .default (p.vars (E.ctl i).var) with
    | none => rw [ht] at h2; exact .inl (by rw [h2.2]; rfl)
    | some s =>
      rw [ht] at h2
      refine .inr ⟨by rw [h1]; exact hv, .inr ⟨?_, .inl ⟨s, by rw [← hv]; exact ht, h2.1, by rw [h2.2.1, hw]⟩⟩⟩
      refine runEffect_dirty_self E h i p ?_
      unfold runEffect effectBody contentEffect
      rw [hv] at hd
      simp [hk, hd, hv, hn, setEl, show textOf E.J .default v = some s from by rw [← hv]; exact ht]

omit [DecidableEq V] in
theorem dec_dirty (p : Page V) (i : Nat) : p.dirty i = true ∨ p.dirty i = false := by cases p.dirty i <;> simp

theorem set_update {E : Env V} {i : Nat} (hi : i < E.n) {q : CProp} {c0 : Content V} {w0 : List String} {v : V} {p : Page V}
    (h : SetInv E i q c0 w0 v p) : SetInv E i q c0 w0 v (updateContents E p) := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · have hel : (updateContents E p).els i = { p.els i with content := (p.els i).content.update E.J (E.ctl i).frozen p.vars } := by
      simp [updateContents, hi]
    refine .inr ⟨h1, ?_⟩
    rw [hel]
    rcases h2 with ⟨a, b, c⟩ | ⟨a, ⟨s, b, c, d⟩ | ⟨x, b, c, d, e⟩⟩
    · exact .inl ⟨a, .step b _, c⟩
    · exact .inr ⟨a, .inl ⟨s, b, by dsimp only; rw [c]; rfl, d⟩⟩
    · exact .inr ⟨a, .inr ⟨x, b, c, .step d _, e⟩⟩

omit [DecidableEq V] in
theorem setInv_other [DecidableEq V] {E : Env V} {i : Nat} {q : CProp} {c0 : Content V} {w0 : List String} {v : V} {p r : Page V}
    (h : SetInv E i q c0 w0 v p) (he : p.error = none) (h1 : (r.els i).content = (p.els i).content)
    (h2 : (r.els i).writes = (p.els i).writes) (h3 : r.vars (E.ctl i).var = p.vars (E.ctl i).var) (h4 : r.dirty i = p.dirty i) :
    SetInv E i q c0 w0 v r := by
  rcases h with h | ⟨a, b⟩
  · rw [he] at h; cases h
  · refine .inr ⟨by rw [h3]; exact a, ?_⟩
    unfold Written at b ⊢
    rw [h1, h2, h4]; exact b

theorem set_flush {E : Env V} {i : Nat} (hi : i < E.n) {q : CProp} (hk : (E.ctl i).kind = .content q)
    (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) {c0 : Content V} {w0 : List String} {v : V}
    (hn : E.J.nullish v = false) (p : Page V) (h : SetInv E i q c0 w0 v p) : SetInv E i q c0 w0 v (flush E p) := by
  refine flushLoop_inv E (SetInv E i q c0 w0 v) (fun r _ _ hr => set_update hi hr) (fun j r he _ hj hd hr => ?_)
    (fun r x _ => .inl rfl) _ p h
  by_cases hji : j = i
  · subst hji
    rcases hr with hr | ⟨a, ⟨_, b, c⟩ | ⟨b, _⟩⟩
    · rw [he] at hr; cases hr
    · exact set_self false hk hn r a b c
    · rw [b] at hd; cases hd
  · obtain ⟨a, b⟩ := effect_content_other E false i j hji r
    obtain ⟨c, d⟩ := effect_var_other E false i j hji (hsole j hj hji) r
    exact setInv_other hr he a b c d

/-- **A changed bound value replaces the children** (bind.content.set). In a page of any elements, let `i` have a content
    binding whose variable no other element binds, and let its effect be scheduled, as after any change of the variable
    (`content_change`). If the variable is neither undefined nor null, then after a flush without error the variable is
    unchanged, and the content is the one that the property setter makes from ToString(ToPrimitive(value)), written once,
    unless the property was strictly equal to the value when the effect ran. -/
theorem content_flush {E : Env V} {i : Nat} (hi : i < E.n) {q : CProp} (hk : (E.ctl i).kind = .content q)
    (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V) (hd : p.dirty i = true)
    (hn : E.J.nullish (p.vars (E.ctl i).var) = false) (he : (flush E p).error = none) :
    (flush E p).vars (E.ctl i).var = p.vars (E.ctl i).var ∧
      Written E i q (p.els i).content (p.els i).writes (p.vars (E.ctl i).var) ((flush E p).els i) := by
  have := set_flush hi hk hsole hn p (.inr ⟨rfl, .inl ⟨hd, .refl, rfl⟩⟩)
  rcases this with h | ⟨a, ⟨b, _⟩ | ⟨_, b⟩⟩
  · rw [he] at h; cases h
  · rw [(flush_done E p he).2 i hi] at b; cases b
  · exact ⟨a, b⟩

/-- **After an assignment** (bind.content.set): `content_flush` for a program that assigns a value that is not strictly equal
    to the old one, in any page, for example after any run. -/
theorem content_change {E : Env V} {i : Nat} (hi : i < E.n) {q : CProp} (hk : (E.ctl i).kind = .content q)
    (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V) (v : V)
    (hc : E.J.strictEq v (p.vars (E.ctl i).var) = false) (hn : E.J.nullish v = false)
    (he : (flush E (assignVar E (E.ctl i).var v p)).error = none) :
    (flush E (assignVar E (E.ctl i).var v p)).vars (E.ctl i).var = v ∧
      Written E i q (p.els i).content (p.els i).writes v ((flush E (assignVar E (E.ctl i).var v p)).els i) := by
  have hv : (assignVar E (E.ctl i).var v p).vars (E.ctl i).var = v := by
    unfold assignVar setVar; rw [ite_eq_right (by simp [hc])]; simp
  have hd : (assignVar E (E.ctl i).var v p).dirty i = true := by
    unfold assignVar setVar; rw [ite_eq_right (by simp [hc])]; simp [hi]
  have hel : (assignVar E (E.ctl i).var v p).els = p.els := by unfold assignVar; simp
  have := content_flush hi hk hsole _ hd (by rw [hv]; exact hn) he
  rw [hv, hel] at this; exact this

omit [DecidableEq V] in
theorem setup_content_other (E : Env V) (h : Bool) (i j : Nat) (hj : j ≠ i) (hv : (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (he : p.error = none) :
    ((setup E h j p).els i).content = (p.els i).content ∧ ((setup E h j p).els i).writes = (p.els i).writes ∧
      (setup E h j p).vars (E.ctl i).var = p.vars (E.ctl i).var ∧ (setup E h j p).dirty i = p.dirty i := by
  rw [setup_eq E h j p he]
  obtain ⟨a, b⟩ := effect_content_other E h i j hj (setupPre E h j p)
  obtain ⟨c, d⟩ := effect_var_other E h i j hj hv (setupPre E h j p)
  rw [setupPre_els] at a b
  exact ⟨a, b, by rw [c]; exact setupPre_vars_other E h j p _ hv, by rw [d]; exact setupPre_dirty_other E h j p i (Ne.symm hv)⟩

omit [DecidableEq V] in
theorem setup_content_self (E : Env V) (h : Bool) (i : Nat) {q : CProp} (hk : (E.ctl i).kind = .content q) (p : Page V)
    (he : p.error = none) : setup E h i p = runEffect E h i p := by
  rw [setup_eq E h i p he]
  unfold setupPre setupValue Ctl.removes; simp [hk]

/-- **When the binding is set up** (bind.content.set): the same after the mount (or the hydration) of a page of any elements,
    for the value that the variable had before. -/
theorem content_mount {E : Env V} (h : Bool) {i : Nat} (hi : i < E.n) {q : CProp} (hk : (E.ctl i).kind = .content q)
    (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (hn : E.J.nullish (p.vars (E.ctl i).var) = false) (he : (mount E h p).error = none) :
    (mount E h p).vars (E.ctl i).var = p.vars (E.ctl i).var ∧
      Written E i q (p.els i).content (p.els i).writes (p.vars (E.ctl i).var) ((mount E h p).els i) := by
  have hse := flush_error_none E _ he
  have h1 : SetInv E i q (p.els i).content (p.els i).writes (p.vars (E.ctl i).var) (setups E h p E.n) := by
    refine setups_at E h (fun r => (r.els i).content = (p.els i).content ∧ (r.els i).writes = (p.els i).writes ∧
        r.vars (E.ctl i).var = p.vars (E.ctl i).var) _ i hi (fun j r hj hji hr h1 => ?_) (fun r hr h1 => ?_)
      (fun j r hj hji hr h1 => ?_) p ⟨rfl, rfl, rfl⟩ hse
    · obtain ⟨a, b, c, _⟩ := setup_content_other E h i j hji (hsole j hj hji) r hr
      exact ⟨a.trans h1.1, b.trans h1.2.1, c.trans h1.2.2⟩
    · rw [setup_content_self E h i hk r hr]
      exact set_self h hk hn r h1.2.2 (by rw [h1.1]; exact .refl) h1.2.1
    · obtain ⟨a, b, c, d⟩ := setup_content_other E h i j hji (hsole j hj hji) r hr
      exact setInv_other h1 hr a b c d
  rcases set_flush hi hk hsole hn _ h1 with h2 | ⟨a, ⟨b, _⟩ | ⟨_, b⟩⟩
  · exact absurd h2 (by show ¬ (mount E h p).error.isSome = true; rw [he]; simp)
  · have : (mount E h p).dirty i = true := b
    rw [show (mount E h p).dirty i = false from (flush_done E _ he).2 i hi] at this; cases this
  · exact ⟨a, b⟩

/-! ## bind.content.nullish -/

/-- The updates of the template do not change the bound property: the content is not that of a template any more, or, for
    example, it has no blocks and its expression tags are static (`static_text`). -/
def Steady (E : Env V) (i : Nat) (q : CProp) (c0 : Content V) : Prop :=
  ∀ c, Reach E.J (E.ctl i).frozen c0 c → getProp E.H q c.nodes = getProp E.H q c0.nodes

/-- The state of a content binding whose bound value was nullish, during a flush. -/
def NullInv (E : Env V) (i : Nat) (q : CProp) (c0 : Content V) (w0 : List String) (p : Page V) : Prop :=
  Reach E.J (E.ctl i).frozen c0 (p.els i).content ∧ (p.els i).writes = w0 ∧
    ((p.dirty i = true ∧ E.J.nullish (p.vars (E.ctl i).var) = true) ∨
      p.vars (E.ctl i).var = E.J.str (getProp E.H q c0.nodes))

theorem null_self {E : Env V} (hJ : JLaws E.J) (h : Bool) {i : Nat} {q : CProp} (hk : (E.ctl i).kind = .content q)
    {c0 : Content V} {w0 : List String} (hst : Steady E i q c0) (p : Page V)
    (hr : Reach E.J (E.ctl i).frozen c0 (p.els i).content) (hw : (p.els i).writes = w0)
    (hv : E.J.nullish (p.vars (E.ctl i).var) = true ∨ p.vars (E.ctl i).var = E.J.str (getProp E.H q c0.nodes)) :
    NullInv E i q c0 w0 (runEffect E h i p) := by
  have hg := hst _ hr
  rcases hv with hv | hv
  · obtain ⟨a, b, _⟩ := content_effect_nullish hJ h i p q hk hv
    exact ⟨by rw [a]; exact hr, by rw [a]; exact hw, .inr (by rw [b, hg])⟩
  · have hd : E.J.strictEq (E.J.str (getProp E.H q (p.els i).content.nodes)) (p.vars (E.ctl i).var) = true := by
      rw [hv, hg, strict_str _ hJ]; simp
    have he : (runEffect E h i p) = setEl i (p.els i) { p with dirty := upd p.dirty i false } := by
      unfold runEffect effectBody contentEffect; simp only [hk, hd, ite_true]
    rw [he]
    exact ⟨by simpa [setEl] using hr, by simpa [setEl] using hw, .inr hv⟩

omit [DecidableEq V] in
theorem nullInv_other [DecidableEq V] {E : Env V} {i : Nat} {q : CProp} {c0 : Content V} {w0 : List String} {p r : Page V}
    (h : NullInv E i q c0 w0 p) (h1 : (r.els i).content = (p.els i).content)
    (h2 : (r.els i).writes = (p.els i).writes) (h3 : r.vars (E.ctl i).var = p.vars (E.ctl i).var) (h4 : r.dirty i = p.dirty i) :
    NullInv E i q c0 w0 r := by
  unfold NullInv at h ⊢; rw [h1, h2, h3, h4]; exact h

theorem null_flush {E : Env V} (hJ : JLaws E.J) {i : Nat} (hi : i < E.n) {q : CProp} (hk : (E.ctl i).kind = .content q)
    (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) {c0 : Content V} {w0 : List String}
    (hst : Steady E i q c0) (p : Page V) (h : NullInv E i q c0 w0 p) : NullInv E i q c0 w0 (flush E p) := by
  refine flushLoop_inv E (NullInv E i q c0 w0) (fun r _ _ hr => ?_) (fun j r _ _ hj _ hr => ?_)
    (fun r x hr => hr) _ p h
  · have hel : (updateContents E r).els i = { r.els i with content := (r.els i).content.update E.J (E.ctl i).frozen r.vars } := by
      simp [updateContents, hi]
    refine ⟨by rw [hel]; exact .step hr.1 _, by rw [hel]; exact hr.2.1, hr.2.2⟩
  · by_cases hji : j = i
    · subst hji
      exact null_self hJ false hk hst r hr.1 hr.2.1 (hr.2.2.imp (·.2) id)
    · obtain ⟨a, b⟩ := effect_content_other E false i j hji r
      obtain ⟨c, d⟩ := effect_var_other E false i j hji (hsole j hj hji) r
      exact nullInv_other hr a b c d

/-- The conclusion of bind.content.nullish: nothing has been written to the element, whose content is the old one with the
    updates of the template, and the variable is the property value. -/
def Taken (E : Env V) (i : Nat) (q : CProp) (c0 : Content V) (w0 : List String) (p : Page V) : Prop :=
  Reach E.J (E.ctl i).frozen c0 (p.els i).content ∧ (p.els i).writes = w0 ∧
    getProp E.H q (p.els i).content.nodes = getProp E.H q c0.nodes ∧
    p.vars (E.ctl i).var = E.J.str (getProp E.H q c0.nodes)

/-- **A bound value that becomes nullish** (bind.content.nullish). In a page of any elements, let `i` have a content binding
    whose variable no other element binds, is undefined or null, and has its effect scheduled. After a flush without error
    the binding has written nothing to the element, and the variable is its property value. -/
theorem nullish_flush {E : Env V} (hJ : JLaws E.J) {i : Nat} (hi : i < E.n) {q : CProp} (hk : (E.ctl i).kind = .content q)
    (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V) (hst : Steady E i q (p.els i).content)
    (hd : p.dirty i = true) (hn : E.J.nullish (p.vars (E.ctl i).var) = true) (he : (flush E p).error = none) :
    Taken E i q (p.els i).content (p.els i).writes (flush E p) := by
  obtain ⟨a, b, c⟩ := null_flush hJ hi hk hsole hst p ⟨.refl, rfl, .inl ⟨hd, hn⟩⟩
  refine ⟨a, b, hst _ a, ?_⟩
  rcases c with ⟨c, _⟩ | c
  · rw [(flush_done E p he).2 i hi] at c; cases c
  · exact c

/-- `nullish_flush` after the assignment of undefined or null (bind.content.nullish). -/
theorem nullish_change {E : Env V} (hJ : JLaws E.J) {i : Nat} (hi : i < E.n) {q : CProp} (hk : (E.ctl i).kind = .content q)
    (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V) (hst : Steady E i q (p.els i).content)
    (v : V) (hc : E.J.strictEq v (p.vars (E.ctl i).var) = false) (hn : E.J.nullish v = true)
    (he : (flush E (assignVar E (E.ctl i).var v p)).error = none) :
    Taken E i q (p.els i).content (p.els i).writes (flush E (assignVar E (E.ctl i).var v p)) := by
  have hv : (assignVar E (E.ctl i).var v p).vars (E.ctl i).var = v := by
    unfold assignVar setVar; rw [ite_eq_right (by simp [hc])]; simp
  have hd : (assignVar E (E.ctl i).var v p).dirty i = true := by
    unfold assignVar setVar; rw [ite_eq_right (by simp [hc])]; simp [hi]
  have hel : (assignVar E (E.ctl i).var v p).els = p.els := by unfold assignVar; simp
  have := nullish_flush hJ hi hk hsole (assignVar E (E.ctl i).var v p) (by rw [hel]; exact hst) hd (by rw [hv]; exact hn) he
  rw [hel] at this; exact this

/-- **A nullish bound value when the binding is set up** (bind.content.nullish): after the mount (or the hydration) of a page of
    any elements the children of the template are left, and the variable is the value of the property that they give. -/
theorem nullish_mount {E : Env V} (hJ : JLaws E.J) (h : Bool) {i : Nat} (hi : i < E.n) {q : CProp}
    (hk : (E.ctl i).kind = .content q) (hsole : ∀ j, j < E.n → j ≠ i → (E.ctl j).var ≠ (E.ctl i).var) (p : Page V)
    (hst : Steady E i q (p.els i).content) (hn : E.J.nullish (p.vars (E.ctl i).var) = true)
    (he : (mount E h p).error = none) :
    Taken E i q (p.els i).content (p.els i).writes (mount E h p) := by
  have hse := flush_error_none E _ he
  have h1 : NullInv E i q (p.els i).content (p.els i).writes (setups E h p E.n) := by
    refine setups_at E h (fun r => (r.els i).content = (p.els i).content ∧ (r.els i).writes = (p.els i).writes ∧
        r.vars (E.ctl i).var = p.vars (E.ctl i).var) _ i hi (fun j r hj hji hr h1 => ?_) (fun r hr h1 => ?_)
      (fun j r hj hji hr h1 => ?_) p ⟨rfl, rfl, rfl⟩ hse
    · obtain ⟨a, b, c, _⟩ := setup_content_other E h i j hji (hsole j hj hji) r hr
      exact ⟨a.trans h1.1, b.trans h1.2.1, c.trans h1.2.2⟩
    · rw [setup_content_self E h i hk r hr]
      exact null_self hJ h hk hst r (by rw [h1.1]; exact .refl) h1.2.1 (.inl (by rw [h1.2.2]; exact hn))
    · obtain ⟨a, b, c, d⟩ := setup_content_other E h i j hji (hsole j hj hji) r hr
      exact nullInv_other h1 a b c d
  obtain ⟨a, b, c⟩ := null_flush hJ hi hk hsole hst _ h1
  refine ⟨a, b, hst _ a, ?_⟩
  rcases c with ⟨c, _⟩ | c
  · have hf : (flush E (setups E h p E.n)).dirty i = false := (flush_done E _ he).2 i hi
    rw [hf] at c; cases c
  · exact c

end

/-! ## bind.content.children-static: the children -/

/-- The rendered branches of a block with their keys and indices. -/
def Branches.entries : Branches V → List (V × Nat × Insts V)
  | .nil => []
  | .cons k i b rest => (k, i, b) :: rest.entries

mutual
/-- An instance is current for the state `σ` (bind.content.children-static): the text of an expression tag is evaluated in the
    state in which it was created if it is static (`fr`), and in `σ` otherwise; the attributes have their values in `σ`; and a
    block renders the branches that it selects in `σ`. -/
def Inst.Ok (J : JsOps V) (fr : Bool) (σ : Store V) : Inst V → Prop
  | .text _ => True
  | .expr f b s => s = exprText J (f (if fr then b else σ))
  | .el _ as kids => (∀ a ∈ as, a.2.2 = attrText J (a.2.1 σ)) ∧ kids.Ok J fr σ
  | .block sel _ cur => cur.entries.map (fun e => (e.1, e.2.1)) = sel σ ∧ cur.Ok J fr σ
/-- The instances of a fragment are current. -/
def Insts.Ok (J : JsOps V) (fr : Bool) (σ : Store V) : Insts V → Prop
  | .nil => True
  | .cons i is => i.Ok J fr σ ∧ is.Ok J fr σ
/-- The rendered branches of a block are current. -/
def Branches.Ok (J : JsOps V) (fr : Bool) (σ : Store V) : Branches V → Prop
  | .nil => True
  | .cons _ _ b rest => b.Ok J fr σ ∧ rest.Ok J fr σ
end

mutual
/-- What an update to the state `σ` may do to content with static expression tags (bind.content.children-static): text and
    expression tags are exactly the old ones; an element has its attributes evaluated in `σ`; a block renders the branches
    that it selects in `σ`, each of them an old branch, of which the same holds, or one created now. -/
def Inst.Keeps [DecidableEq V] (J : JsOps V) (σ : Store V) : Inst V → Inst V → Prop
  | .text s, x => x = .text s
  | .expr f b s, x => x = .expr f b s
  | .el tag as kids, x =>
    ∃ kids', x = .el tag (as.map (fun a => (a.1, a.2.1, attrText J (a.2.1 σ)))) kids' ∧ kids.Keeps J σ kids'
  | .block sel brs cur, x =>
    ∃ cur', x = .block sel brs cur' ∧ cur'.entries.map (fun e => (e.1, e.2.1)) = sel σ ∧
      ∀ e ∈ cur'.entries, cur.KeepsAt J σ brs e.1 e.2.1 e.2.2
/-- `Inst.Keeps` for the nodes of a fragment, which are the same nodes in the same order. -/
def Insts.Keeps [DecidableEq V] (J : JsOps V) (σ : Store V) : Insts V → Insts V → Prop
  | .nil, x => x = .nil
  | .cons i is, x => ∃ i' is', x = .cons i' is' ∧ i.Keeps J σ i' ∧ is.Keeps J σ is'
/-- The branch `b'` with the key `k` and the index `i` is the old one with them, or is created in `σ` if there was none. -/
def Branches.KeepsAt [DecidableEq V] (J : JsOps V) (σ : Store V) : Branches V → List (List (TNode V)) → V → Nat → Insts V → Prop
  | .nil, brs, _, i, b' => b' = creates J σ (brs.getD i [])
  | .cons k' i' b rest, brs, k, i, b' => if k' = k ∧ i' = i then b.Keeps J σ b' else rest.KeepsAt J σ brs k i b'
end

theorem mkBranches_entries (find : V → Nat → Option (Insts V)) (fresh : List (Insts V)) (ks : List (V × Nat)) :
    (mkBranches find fresh ks).entries = ks.map (fun e => (e.1, e.2, (find e.1 e.2).getD (fresh.getD e.2 .nil))) := by
  induction ks with
  | nil => rfl
  | cons a ks ih => obtain ⟨k, i⟩ := a; simp [mkBranches, Branches.entries, ih]

theorem branches_ok_iff (J : JsOps V) (fr : Bool) (σ : Store V) : ∀ bs : Branches V,
    bs.Ok J fr σ ↔ ∀ e ∈ bs.entries, e.2.2.Ok J fr σ
  | .nil => by simp [Branches.Ok, Branches.entries]
  | .cons k i b rest => by simp [Branches.Ok, Branches.entries, branches_ok_iff J fr σ rest]

theorem createBranches_getD (J : JsOps V) (σ : Store V) : ∀ (brs : List (List (TNode V))) (i : Nat),
    (createBranches J σ brs).getD i .nil = creates J σ (brs.getD i [])
  | [], i => by simp [createBranches, creates]
  | b :: bs, 0 => by simp [createBranches]
  | b :: bs, i + 1 => by simpa [createBranches] using createBranches_getD J σ bs i

mutual
/-- A new instance is current (sec-instantiatefragment). -/
theorem create_ok (J : JsOps V) (fr : Bool) (σ : Store V) : ∀ t : TNode V, (create J σ t).Ok J fr σ
  | .text s => by simp [create, Inst.Ok]
  | .expr f => by simp [create, Inst.Ok]
  | .el tag as kids => by
    simp only [create, Inst.Ok]
    exact ⟨fun a ha => by
      simp only [mkAttrs, List.mem_map] at ha; obtain ⟨x, _, rfl⟩ := ha; rfl, creates_ok J fr σ kids⟩
  | .block sel brs => by
    simp only [create, Inst.Ok]
    refine ⟨by rw [mkBranches_entries]; simp [Function.comp_def], ?_⟩
    rw [branches_ok_iff, mkBranches_entries]
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    exact createBranches_ok J fr σ brs a.2
theorem creates_ok (J : JsOps V) (fr : Bool) (σ : Store V) : ∀ ts : List (TNode V), (creates J σ ts).Ok J fr σ
  | [] => by simp [creates, Insts.Ok]
  | t :: ts => by simp only [creates, Insts.Ok]; exact ⟨create_ok J fr σ t, creates_ok J fr σ ts⟩
theorem createBranches_ok (J : JsOps V) (fr : Bool) (σ : Store V) : ∀ (brs : List (List (TNode V))) (i : Nat),
    ((createBranches J σ brs).getD i .nil).Ok J fr σ
  | [], i => by simp [createBranches, Insts.Ok]
  | b :: bs, 0 => by simpa [createBranches] using creates_ok J fr σ b
  | b :: bs, i + 1 => by simpa [createBranches] using createBranches_ok J fr σ bs i
end

section
variable [DecidableEq V]

theorem find_ok (J : JsOps V) (fr : Bool) (σ : Store V) (k : V) (i : Nat) (b : Insts V) : ∀ bs : Branches V,
    bs.Ok J fr σ → bs.find k i = some b → b.Ok J fr σ
  | .nil, _, h => by simp [Branches.find] at h
  | .cons k' i' b' rest, h, hf => by
    unfold Branches.find at hf
    split at hf
    · cases hf; exact h.1
    · exact find_ok J fr σ k i b rest h.2 hf

mutual
/-- An update makes an instance current for the new state, whatever the old one was. -/
theorem update_ok (J : JsOps V) (fr : Bool) (σ0 σ : Store V) : ∀ x : Inst V, x.Ok J fr σ0 → (x.update J fr σ).Ok J fr σ
  | .text s, _ => by simp [Inst.update, Inst.Ok]
  | .expr f b s, h => by
    unfold Inst.update
    cases fr with
    | false => simp [Inst.Ok]
    | true => simpa [Inst.Ok] using h
  | .el tag as kids, h => by
    simp only [Inst.update, Inst.Ok]
    exact ⟨fun a ha => by
      simp only [List.mem_map] at ha; obtain ⟨x, _, rfl⟩ := ha; rfl, updates_ok J fr σ0 σ kids h.2⟩
  | .block sel brs cur, h => by
    simp only [Inst.update, Inst.Ok]
    refine ⟨by rw [mkBranches_entries]; simp [Function.comp_def], ?_⟩
    rw [branches_ok_iff, mkBranches_entries]
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    dsimp only
    cases hf : (cur.update J fr σ).find a.1 a.2 with
    | none => exact createBranches_ok J fr σ brs a.2
    | some b => exact find_ok J fr σ _ _ _ _ (updateBranches_ok J fr σ0 σ cur h.2) hf
theorem updates_ok (J : JsOps V) (fr : Bool) (σ0 σ : Store V) : ∀ x : Insts V, x.Ok J fr σ0 → (x.update J fr σ).Ok J fr σ
  | .nil, _ => by simp [Insts.update, Insts.Ok]
  | .cons i is, h => by
    simp only [Insts.update, Insts.Ok]
    exact ⟨update_ok J fr σ0 σ i h.1, updates_ok J fr σ0 σ is h.2⟩
theorem updateBranches_ok (J : JsOps V) (fr : Bool) (σ0 σ : Store V) : ∀ x : Branches V, x.Ok J fr σ0 →
    (x.update J fr σ).Ok J fr σ
  | .nil, _ => by simp [Branches.update, Branches.Ok]
  | .cons k i b rest, h => by
    simp only [Branches.update, Branches.Ok]
    exact ⟨updates_ok J fr σ0 σ b h.1, updateBranches_ok J fr σ0 σ rest h.2⟩
end

mutual
/-- **An update does not touch a static expression tag** (bind.content.children-static), wherever it is in the content. -/
theorem update_keep (J : JsOps V) (σ : Store V) : ∀ x : Inst V, x.Keeps J σ (x.update J true σ)
  | .text s => by simp [Inst.update, Inst.Keeps]
  | .expr f b s => by simp [Inst.update, Inst.Keeps]
  | .el tag as kids => by
    simp only [Inst.update, Inst.Keeps]
    exact ⟨_, rfl, update_keeps J σ kids⟩
  | .block sel brs cur => by
    simp only [Inst.update, Inst.Keeps]
    refine ⟨_, rfl, by rw [mkBranches_entries]; simp [Function.comp_def], ?_⟩
    rw [mkBranches_entries]
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    exact update_keepsAt J σ brs a.1 a.2 cur
/-- `update_keep` for a fragment. -/
theorem update_keeps (J : JsOps V) (σ : Store V) : ∀ x : Insts V, x.Keeps J σ (x.update J true σ)
  | .nil => by simp [Insts.update, Insts.Keeps]
  | .cons i is => by
    simp only [Insts.update, Insts.Keeps]
    exact ⟨_, _, rfl, update_keep J σ i, update_keeps J σ is⟩
theorem update_keepsAt (J : JsOps V) (σ : Store V) (brs : List (List (TNode V))) (k : V) (i : Nat) : ∀ x : Branches V,
    x.KeepsAt J σ brs k i (((x.update J true σ).find k i).getD ((createBranches J σ brs).getD i .nil))
  | .nil => by
    simp only [Branches.update, Branches.find, Branches.KeepsAt, Option.getD_none]
    exact createBranches_getD J σ brs i
  | .cons k' i' b rest => by
    simp only [Branches.update, Branches.find, Branches.KeepsAt]
    split
    · exact update_keeps J σ b
    · exact update_keepsAt J σ brs k i rest
end

/-! ## A run of a page -/

/-- The children `k'` come from `k` by updates that leave the static expression tags as they are. -/
inductive KeptBy (J : JsOps V) (k : Insts V) : Insts V → Prop where
  | refl : KeptBy J k k
  | step {k1 k2} (h : KeptBy J k k1) (σ : Store V) (hs : k1.Keeps J σ k2) : KeptBy J k k2

/-- The state of the content of `i` during a run that started with the children `k0`. -/
structure Static (E : Env V) (i : Nat) (k0 : Insts V) (p : Page V) : Prop where
  ok : ∀ k, (p.els i).content = .tmpl k → ∃ σ, k.Ok E.J true σ ∧ (p.stale = false → σ = p.vars)
  kept : ∀ k, (p.els i).content = .tmpl k → KeptBy E.J k0 k

omit [DecidableEq V] in
/-- What everything but an update of the contents does: the content stays or is replaced by nodes, and a variable changes only
    if the contents are then stale. -/
def Move (i : Nat) (p q : Page V) : Prop :=
  ((q.els i).content = (p.els i).content ∨ ∃ d, (q.els i).content = .dom d) ∧
    ((q.vars = p.vars ∧ q.stale = p.stale) ∨ q.stale = true)

omit [DecidableEq V] in
theorem Move.refl (i : Nat) (p : Page V) : Move i p p := ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩

omit [DecidableEq V] in
theorem Move.trans {i : Nat} {p q r : Page V} (h1 : Move i p q) (h2 : Move i q r) : Move i p r := by
  refine ⟨?_, ?_⟩
  · rcases h2.1 with h | h
    · rw [h]; exact h1.1
    · exact .inr h
  · rcases h2.2 with ⟨a, b⟩ | h
    · rcases h1.2 with ⟨c, d⟩ | c
      · exact .inl ⟨a.trans c, b.trans d⟩
      · exact .inr (b.trans c)
    · exact .inr h

theorem static_move {E : Env V} {i : Nat} {k0 : Insts V} {p q : Page V} (h : Static E i k0 p) (hm : Move i p q) :
    Static E i k0 q := by
  have key : ∀ k, (q.els i).content = .tmpl k → (p.els i).content = .tmpl k := by
    intro k hk
    rcases hm.1 with h1 | ⟨d, h1⟩
    · rw [← h1]; exact hk
    · rw [h1] at hk; cases hk
  refine ⟨fun k hk => ?_, fun k hk => h.kept k (key k hk)⟩
  obtain ⟨σ, h1, h2⟩ := h.ok k (key k hk)
  refine ⟨σ, h1, fun hs => ?_⟩
  rcases hm.2 with ⟨a, b⟩ | a
  · rw [a]; exact h2 (b ▸ hs)
  · rw [a] at hs; cases hs

omit [DecidableEq V] in
theorem move_setVar (E : Env V) (i b : Nat) (v : V) (p : Page V) : Move i p (setVar E b v p) := by
  refine ⟨.inl (by simp), ?_⟩
  unfold setVar; split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr rfl

omit [DecidableEq V] in
theorem move_setEl (i j : Nat) (e : El V) (p : Page V) (h : e.content = (p.els j).content ∨ ∃ d, e.content = .dom d) :
    Move i p (setEl j e p) := by
  refine ⟨?_, .inl ⟨rfl, rfl⟩⟩
  by_cases hij : i = j
  · subst hij; simpa [setEl] using h
  · exact .inl (by simp [setEl, hij])

omit [DecidableEq V] in
theorem move_setChecked (i j : Nat) (c : Bool) (p : Page V) : Move i p (setChecked j c p) := by
  refine ⟨.inl ?_, .inl ⟨rfl, rfl⟩⟩
  rcases setChecked_form j c p i with h | ⟨d, h⟩ <;> rw [h]

omit [DecidableEq V] in
theorem move_effect (E : Env V) (h : Bool) (i j : Nat) (p : Page V) : Move i p (effectBody E h j p) := by
  unfold effectBody; dsimp only
  split
  · split
    · rename_i e' he
      refine move_setEl i j e' p (.inl ?_)
      rcases valueEffect_ok he with ⟨h', _⟩ | ⟨s, _, h'⟩ <;> subst h' <;> simp
    · exact .refl i p
  · exact move_setChecked i j _ p
  · split
    · exact .refl i p
    · exact move_setChecked i j _ p
  · refine move_setEl i j _ p (.inl ?_)
    unfold filesEffect; split <;> rfl
  · split
    · rename_i e' he
      refine move_setEl i j e' p ?_
      unfold contentEffect at he
      split at he
      · simp at he; rw [← he]; exact .inl rfl
      · split at he
        · simp at he
        · split at he
          · simp at he; rw [← he]; exact .inr ⟨_, rfl⟩
          · simp at he
    · rename_i e' w he
      refine (move_setEl i j e' p ?_).trans (move_setVar E i _ w _)
      unfold contentEffect at he
      split at he
      · simp at he
      · split at he
        · simp at he; rw [← he.1]; exact .inl rfl
        · split at he <;> simp at he
    · exact .refl i p
  · exact .refl i p

omit [DecidableEq V] in
theorem move_runEffect (E : Env V) (h : Bool) (i j : Nat) (p : Page V) : Move i p (runEffect E h j p) :=
  Move.trans (q := { p with dirty := upd p.dirty j false }) ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩ (move_effect E h i j _)

omit [DecidableEq V] in
theorem move_setup (E : Env V) (h : Bool) (i j : Nat) (p : Page V) (he : p.error = none) : Move i p (setup E h j p) := by
  rw [setup_eq E h j p he]
  refine Move.trans (q := setupPre E h j p) ?_ (move_runEffect E h i j _)
  have h1 : Move i p (if h && (E.ctl j).removes (p.els j).type then { p with micro := p.micro ++ [.removeDefaults j] } else p) := by
    split
    · exact ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩
    · exact .refl i p
  unfold setupPre; dsimp only
  split
  · exact h1.trans (move_setVar E i _ _ _)
  · exact h1

theorem static_update {E : Env V} {i : Nat} (hi : i < E.n) (hf : (E.ctl i).frozen = true) {k0 : Insts V} {p : Page V}
    (h : Static E i k0 p) : Static E i k0 (updateContents E p) := by
  have hc : ((updateContents E p).els i).content = (p.els i).content.update E.J true p.vars := by
    simp [updateContents, hi, hf]
  have key : ∀ k, ((updateContents E p).els i).content = .tmpl k →
      ∃ k1, (p.els i).content = .tmpl k1 ∧ k = k1.update E.J true p.vars := by
    intro k hk
    rw [hc] at hk
    cases h1 : (p.els i).content with
    | tmpl k1 => rw [h1] at hk; exact ⟨k1, rfl, by simpa [Content.update] using hk.symm⟩
    | dom d => rw [h1] at hk; cases hk
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨k1, h1, rfl⟩ := key k hk
    obtain ⟨σ, h2, _⟩ := h.ok k1 h1
    exact ⟨p.vars, updates_ok E.J true σ p.vars k1 h2, fun _ => rfl⟩
  · obtain ⟨k1, h1, rfl⟩ := key k hk
    exact .step (h.kept k1 h1) p.vars (update_keeps E.J p.vars k1)

theorem static_flush {E : Env V} {i : Nat} (hi : i < E.n) (hf : (E.ctl i).frozen = true) {k0 : Insts V} {p : Page V}
    (h : Static E i k0 p) : Static E i k0 (flush E p) :=
  flushLoop_inv E (Static E i k0) (fun _ _ _ hp => static_update hi hf hp)
    (fun j q _ _ _ _ hp => static_move hp (move_runEffect E false i j q)) (fun _ _ hp => ⟨hp.ok, hp.kept⟩) _ p h

omit [DecidableEq V] in
theorem move_foldl {α : Type} (i : Nat) (f : Page V → α → Page V) (hf : ∀ p a, Move i p (f p a)) :
    ∀ (l : List α) (p : Page V), Move i p (l.foldl f p) := by
  intro l
  induction l with
  | nil => exact fun p => .refl i p
  | cons a l ih => intro p; exact (hf p a).trans (ih _)

omit [DecidableEq V] in
theorem move_runMicro (E : Env V) (i : Nat) (m : Micro) (p : Page V) : Move i p (runMicro E m p) := by
  cases m with
  | derive j => exact move_setVar E i _ _ p
  | removeDefaults j =>
    obtain ⟨a, b, c, _, _, _, _, d, _⟩ := runMicro_removeDefaults E j p
    refine ⟨.inl ?_, .inl ⟨c, d⟩⟩
    by_cases hij : i = j
    · subst hij; rw [a]
      unfold strip removeValueAttr; dsimp only; split <;> split <;> simp
    · rcases b i hij with h | ⟨_, h⟩ <;> rw [h]

theorem static_tick {E : Env V} {i : Nat} (hi : i < E.n) (hf : (E.ctl i).frozen = true) {k0 : Insts V} {p : Page V}
    (h : Static E i k0 p) : Static E i k0 (tick E p) := by
  have h1 : Static E i k0 (drain E p) := by
    unfold drain; simp only [memo_eq]
    split
    · exact h
    · exact static_move (static_move (q := { p with micro := [] }) h ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩)
        (move_foldl i _ (fun q m => move_runMicro E i m q) _ _)
  have h2 := static_flush hi hf h1
  unfold tick; simp only [memo_eq]
  split
  · exact h2
  · refine static_move (static_move (q := { flush E (drain E p) with resync := [] }) h2 ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩)
      (move_foldl i _ (fun q r => ?_) _ _)
    unfold runResync; dsimp only
    split
    · exact .refl i q
    · split
      · exact move_setEl i r.1 _ q (.inl (by simp))
      · exact ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩

omit [DecidableEq V] in
theorem move_edit (H : Host V) (i j : Nat) (p : Page V) (x : Edit V) : Move i p (edit H j p x) := by
  cases x with
  | value s => exact move_setEl i j _ p (.inl (by split <;> rfl))
  | partialDate s => exact move_setEl i j _ p (.inl rfl)
  | checked c => exact move_setChecked i j c p
  | files f => exact move_setEl i j _ p (.inl rfl)
  | content d => exact move_setEl i j _ p (.inr ⟨d, rfl⟩)
  | type t =>
    refine move_setEl i j _ p (.inl ?_)
    unfold El.setType; split
    · split <;> rfl
    · rfl

omit [DecidableEq V] in
theorem move_listener (E : Env V) (i j : Nat) (p : Page V) : Move i p (listener E j p) := by
  unfold listener; dsimp only
  split
  · split
    · exact ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩
    · exact (move_setVar E i _ _ p).trans ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩
  · exact move_setVar E i _ _ p
  · exact move_setVar E i _ _ p
  · split <;> exact move_setVar E i _ _ p
  · exact move_setVar E i _ _ p
  · exact .refl i p

theorem static_step {E : Env V} {i : Nat} (hi : i < E.n) (hf : (E.ctl i).frozen = true) {k0 : Insts V} {p : Page V}
    (h : Static E i k0 p) (s : Step V) : Static E i k0 (step E p s) := by
  unfold step; rw [memo_eq]
  cases s with
  | assign b v =>
    dsimp only; split
    · exact h
    · exact static_move h ((move_setVar E i b v p).trans ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩)
  | user j x =>
    dsimp only; split
    · exact h
    · exact static_move h ((move_edit E.H i j p x).trans (move_listener E i j _))
  | silent j x =>
    dsimp only; split
    · exact h
    · exact static_move h (move_edit E.H i j p x)
  | flush => exact static_flush hi hf h
  | tick => exact static_tick hi hf h

omit [DecidableEq V] in
/-- The elements whose expression tags are static (bind.content.children-static): those with a content binding and a
    `contenteditable` attribute that is valueless or has the static text value `true`. -/
theorem frozen_iff (c : Ctl V) : c.frozen = true ↔ (∃ q, c.kind = .content q) ∧ (c.ce = .valueless ∨ c.ce = .text "true") := by
  unfold Ctl.frozen
  cases hk : c.kind <;> simp

/-- **The expression tags of an editable element are evaluated once** (bind.content.children-static). Let `i` be an element of a
    page of any elements with a content binding and a `contenteditable` attribute that is valueless or has the static text
    value `true`, and with the children `kids`, created in the state `σ` of the variables. After the mount (or the
    hydration), any run of assignments, user edits, flushes and ticks, and a flush without error, let its content still be
    that of the template (no binding and no user has replaced it), `k`. Then
    * `k` is current: the text of each expression tag is evaluated in the state in which it was created, every attribute has
      its value in the present state, and every block renders the branches that it selects now;
    * `k` comes from the instance created at the mount by updates that leave each static expression tag as it is and create the
      other branches in the state of that update. -/
theorem children_static {E : Env V} {i : Nat} (hi : i < E.n)
    (hf : (∃ q, (E.ctl i).kind = .content q) ∧ ((E.ctl i).ce = .valueless ∨ (E.ctl i).ce = .text "true"))
    (h : Bool) (σ : Store V) (els : Nat → El V) (kids : List (TNode V)) (hc : (els i).content = .tmpl (creates E.J σ kids))
    (l : List (Step V)) (k : Insts V) :
    let q := flush E (run E (mount E h (Page.start σ els)) l)
    q.error = none → (q.els i).content = .tmpl k → k.Ok E.J true q.vars ∧ KeptBy E.J (creates E.J σ kids) k := by
  intro q he hk
  have hf' := (frozen_iff (E.ctl i)).mpr hf
  have h0 : Static E i (creates E.J σ kids) (Page.start σ els) := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have : (els i).content = .tmpl k := hk
      rw [hc] at this; cases this
      exact ⟨σ, creates_ok E.J true σ kids, fun _ => rfl⟩
    · have : (els i).content = .tmpl k := hk
      rw [hc] at this; cases this; exact .refl
  have h1 : Static E i (creates E.J σ kids) (mount E h (Page.start σ els)) :=
    static_flush hi hf' (setups_inv E h (Static E i (creates E.J σ kids))
      (fun j p _ hp hs => static_move hs (move_setup E h i j p hp)) _ h0 E.n (Nat.le_refl _))
  have h2 : ∀ (l : List (Step V)) (p : Page V), Static E i (creates E.J σ kids) p → Static E i (creates E.J σ kids) (run E p l) := by
    intro l
    induction l with
    | nil => exact fun _ hp => hp
    | cons s l ih => intro p hp; exact ih _ (static_step hi hf' hp s)
  have h3 := static_flush hi hf' (h2 l _ h1)
  obtain ⟨σ', h4, h5⟩ := h3.ok k hk
  have := h5 (flush_done E _ he).1
  subst this
  exact ⟨h4, h3.kept k hk⟩

/-! ## Content without blocks -/

mutual
/-- An instance without blocks. -/
def Inst.Plain : Inst V → Prop
  | .text _ => True
  | .expr _ _ _ => True
  | .el _ _ kids => kids.Plain
  | .block _ _ _ => False
/-- A fragment without blocks. -/
def Insts.Plain : Insts V → Prop
  | .nil => True
  | .cons i is => i.Plain ∧ is.Plain
end

omit [DecidableEq V] in
theorem textContents_append (a b : List DNode) : textContents (a ++ b) = textContents a ++ textContents b := by
  induction a with
  | nil => simp [textContents]
  | cons x a ih => simp [textContents, ih, String.append_assoc]

mutual
theorem update_text (J : JsOps V) (σ : Store V) : ∀ x : Inst V, x.Plain →
    textContents (x.update J true σ).dom = textContents x.dom ∧ (x.update J true σ).Plain
  | .text s, _ => by simp [Inst.update, Inst.Plain]
  | .expr f b s, _ => by simp [Inst.update, Inst.Plain]
  | .el tag as kids, h => by
    have := updates_text J σ kids h
    simp only [Inst.update, Inst.dom, textContents, DNode.textContent, Inst.Plain]
    exact ⟨by rw [this.1], this.2⟩
  | .block _ _ _, h => h.elim
theorem updates_text (J : JsOps V) (σ : Store V) : ∀ x : Insts V, x.Plain →
    textContents (x.update J true σ).dom = textContents x.dom ∧ (x.update J true σ).Plain
  | .nil, _ => by simp [Insts.update, Insts.Plain]
  | .cons i is, h => by
    have h1 := update_text J σ i h.1
    have h2 := updates_text J σ is h.2
    simp only [Insts.update, Insts.dom, Insts.Plain, textContents_append]
    exact ⟨by rw [h1.1, h2.1], h1.2, h2.2⟩
end

/-- **The text of an editable element does not follow its template** (bind.content.children-static): if the expression tags are
    static and the content has no blocks, no update changes its `textContent`. So the hypothesis `Steady` of the theorems
    about bind.content.nullish holds for `bind:textContent`. -/
theorem static_text {E : Env V} {i : Nat} (hf : (E.ctl i).frozen = true) (k : Insts V) (hk : k.Plain) :
    Steady E i .textContent (.tmpl k) := by
  have key : ∀ c, Reach E.J true (.tmpl k) c → ∃ k', c = .tmpl k' ∧ k'.Plain ∧ textContents k'.dom = textContents k.dom := by
    intro c hc
    induction hc with
    | refl => exact ⟨k, rfl, hk, rfl⟩
    | step _ σ ih =>
      obtain ⟨k', rfl, h1, h2⟩ := ih
      have := updates_text E.J σ k' h1
      exact ⟨_, rfl, this.2, by rw [this.1, h2]⟩
  intro c hc
  rw [hf] at hc
  obtain ⟨k', rfl, _, h⟩ := key c hc
  exact h

/-- `Steady` holds for content that is not that of a template any more. -/
theorem steady_dom (E : Env V) (i : Nat) (q : CProp) (d : List DNode) : Steady E i q (.dom d) := by
  intro c hc; rw [reach_dom hc]

end

end SvelteRender.Pkg11Bindings05
