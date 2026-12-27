/-
  Annex D.6 (SvelteRender), work package 02-markup-14: the requirements on `option` values and on the `value` and `multiple`
  attributes of a `select`, for every run.

  * `option_value`, `option_implicit`, `option_text`: html.option.value, html.option.implicit-value.
  * `select_initial`, `select_updated`, `select_undefined`, `select_options`, `select_always`: html.select.value,
    html.select.value-update, html.select.multiple-value, html.select.spread.
  * `multiple_nullish_initial`, `multiple_nullish`, `multiple_invalid_initial`, `multiple_invalid`: html.select.multiple-nullish,
    html.select.multiple-invalid.
  * `no_value`, `initial_by_options`, `multiple_later`: html.select.spread, html.select.multiple-dynamic.
  * `dom_attrs`: the attributes that the element does not get.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-02-14.
-/
import SvelteRender.Pkg02Markup14Select

namespace SvelteRender.Pkg02Markup14

open SvelteRender.Pkg11Bindings05 (JsOps Store)
open SvelteRender.Pkg11Bindings06

variable {V : Type}

/-! ## The values of options -/

section
variable [DecidableEq V]

/-- The option element at a position of the page, and the option of the template there. -/
theorem option_at (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) {j : Nat} {k : V} {t : OptT V}
    (hj : (T.opts (after S T σ l).seen)[j]? = some (k, t)) :
    ∃ o, (after S T σ l).st.opts[j]? = some o ∧ fix o = fix (mkOpt S.J k t) := by
  have h := congrArg (fun l => l[j]?) (options_exact S T σ l)
  simp only [List.getElem?_map, hj, Option.map_some] at h
  cases ho : (after S T σ l).st.opts[j]? with
  | none => rw [ho] at h; cases h
  | some o => rw [ho] at h; exact ⟨o, rfl, Option.some.inj h⟩

/-- **html.option.value**: in every run, an `option` with a `value` attribute whose value is `v` in the state of the last update
    has as `value` property the String of `v`, which is empty for undefined and null, and `v` itself, not converted, is its value
    for matching. -/
theorem option_value (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) {j : Nat} {k v : V} {t : OptT V}
    (hj : (T.opts (after S T σ l).seen)[j]? = some (k, t)) (hv : t.value = some v) :
    ∃ o, (after S T σ l).st.opts[j]? = some o ∧ o.ov S.J = v ∧ o.valueProp = (Pkg11Bindings05.attrText S.J v).getD "" ∧
      (S.J.nullish v = true → o.valueProp = "") := by
  obtain ⟨o, h1, h2⟩ := option_at S T σ l hj
  have h3 : o.mem = some v := (congrArg (·.mem) h2).trans (by show t.mem = _; unfold OptT.mem; rw [hv])
  have h4 : o.attr = some ((Pkg11Bindings05.attrText S.J v).getD "") :=
    (congrArg (·.attr) h2).trans (by show t.attr S.J = _; unfold OptT.attr; rw [hv]; rfl)
  refine ⟨o, h1, by unfold Opt.ov; rw [h3]; rfl, by unfold Opt.valueProp; rw [h4]; rfl, fun hn => ?_⟩
  unfold Opt.valueProp; rw [h4]; unfold Pkg11Bindings05.attrText; rw [ite_eq_left hn]; rfl

/-- **html.option.implicit-value**: in every run, an `option` without a `value` attribute whose content is a single expression tag
    has the value `v` of the expression, not converted, as its value for matching; its text is the text of the tag, and it gets
    no `value` attribute. -/
theorem option_implicit (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) {j : Nat} {k v : V} {t : OptT V}
    (hj : (T.opts (after S T σ l).seen)[j]? = some (k, t)) (hv : t.value = none) (hk : t.kids = [.expr v]) :
    ∃ o, (after S T σ l).st.opts[j]? = some o ∧ o.ov S.J = v ∧ o.text = Pkg11Bindings05.exprText S.J v ∧ o.attr = none := by
  obtain ⟨o, h1, h2⟩ := option_at S T σ l hj
  have h3 : o.mem = some v := (congrArg (·.mem) h2).trans (by show t.mem = _; unfold OptT.mem; rw [hv, hk])
  refine ⟨o, h1, by unfold Opt.ov; rw [h3]; rfl, (congrArg (·.text) h2).trans ?_, (congrArg (·.attr) h2).trans ?_⟩
  · show t.text S.J = _; unfold OptT.text; rw [hk]; simp
  · show t.attr S.J = _; unfold OptT.attr; rw [hv]; rfl

/-! ## The selection by a value -/

/-- `sel` is the selection that the value `v` gives for options with the values `vals` (html.select.value,
    html.select.multiple-value): with `multiple`, an option is selected exactly when `v` includes its value (SameValueZero);
    without it, exactly when its value is the same as `v` (SameValue) and that of no option before it is. -/
def Selects (S : SelOps V) (m : Bool) (v : V) (vals : List V) (sel : List Bool) : Prop :=
  sel.length = vals.length ∧ ∀ (j : Nat) x, vals[j]? = some x → (sel[j]? = some true ↔
    if m then S.J.includes v x = true
    else S.J.same x v = true ∧ ∀ i y, i < j → vals[i]? = some y → S.J.same y v = false)

omit [DecidableEq V] in
theorem firstOnly_length (q : Opt V → Bool) (os : List (Opt V)) : (firstOnly q os).length = os.length := by
  induction os with
  | nil => rfl
  | cons o os ih => unfold firstOnly; split <;> simp [ih]

omit [DecidableEq V] in
theorem selects_wanted (S : SelOps V) (m : Bool) (v : V) (os : List (Opt V)) :
    Selects S m v (os.map (·.ov S.J)) (wanted S m v os) := by
  refine ⟨?_, fun j x hx => ?_⟩
  · unfold wanted; split
    · simp
    · simp [firstOnly_length]
  · rw [List.getElem?_map] at hx
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hx
    cases m with
    | true => unfold wanted; simp [ho]
    | false =>
      rw [wanted_single]
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨o', h1, h2, h3⟩
        rw [ho] at h1; cases h1
        refine ⟨h2, fun i y hi hy => ?_⟩
        rw [List.getElem?_map] at hy
        obtain ⟨o', h4, rfl⟩ := Option.map_eq_some_iff.mp hy
        exact h3 i o' hi h4
      · rintro ⟨h2, h3⟩
        exact ⟨o, ho, h2, fun i o' hi ho' => h3 i _ hi (by rw [List.getElem?_map, ho']; rfl)⟩

omit [DecidableEq V] in
/-- If no option matches, no option is selected (html.select.value), and an array that includes nothing deselects every option
    (html.select.multiple-value). -/
theorem Selects.none {S : SelOps V} {m : Bool} {v : V} {vals : List V} {sel : List Bool} (h : Selects S m v vals sel)
    (hn : ∀ x ∈ vals, (if m then S.J.includes v x else S.J.same x v) = false) : ∀ b ∈ sel, b = false := by
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hj' : j < vals.length := by rw [← h.1]; exact hj
  have h1 := h.2 j _ (List.getElem?_eq_getElem hj')
  have h2 := hn _ (List.getElem_mem hj')
  rw [List.getElem?_eq_getElem hj] at h1
  cases hs : sel[j] with
  | false => rfl
  | true =>
    have h3 := h1.mp (by rw [hs])
    cases m
    · simp only [Bool.false_eq_true, ite_false] at h2 h3; rw [h2] at h3; exact absurd h3.1 (by simp)
    · simp only [ite_true] at h2 h3; rw [h2] at h3; cases h3

/-- The values of the options of the template in the state `σ`. -/
def SelT.vals (J : JsOps V) (T : SelT V) (σ : Store V) : List V := (T.opts σ).map (fun kt => optVal J kt.2)

theorem selects_page (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) {m : Bool} {v : V}
    (h : (after S T σ l).st.opts.map (·.sel) = wanted S m v (after S T σ l).st.opts) :
    Selects S m v (T.vals S.J (after S T σ l).seen) ((after S T σ l).st.opts.map (·.sel)) := by
  rw [h]; unfold SelT.vals; rw [← (seen_ov S T σ l).2]; exact selects_wanted S m v _

/-- **The initial selection** (html.select.value, html.select.multiple-value, html.select.spread): if the attributes, or the
    properties of a spread attribute, give a value `v` that is not undefined, the mount selects the options that match it, after the
    options have been created, whatever their `selected` attributes are; with `multiple`, if `v` is an array. -/
theorem select_initial (S : SelOps V) (T : SelT V) (σ : Store V) {v : V} (hv : get "value" (T.attrsOf S.J σ) = some v)
    (hu : S.isUndef v = false) (hs : Settable S (multOf S.J (T.attrsOf S.J σ)) v) :
    Selects S (multOf S.J (T.attrsOf S.J σ)) v (T.vals S.J σ) ((mount S T σ).st.opts.map (·.sel)) :=
  selects_page S T σ [] (mount_matched S T σ v (known_of_get hv hu) hs)

/-- **html.select.value-update**, the value; html.select.spread, an update: in every run, whatever the user has selected, if the
    flush gives the attribute another value, or changes an attribute of a `select` with a spread attribute, and the value is `v`
    then, not undefined, the flush selects the options that match `v`; with `multiple`, if `v` is an array. -/
theorem select_updated (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) {v : V}
    (hc : get "value" (after S T σ l).st.attrs ≠ some v ∨
      (T.spread = true ∧ (after S T σ l).st.attrs ≠ carry S.J (after S T σ l).st.attrs (T.attrsOf S.J (after S T σ l).vars))) :
    let p := after S T σ (l ++ [.flush])
    get "value" (T.attrsOf S.J p.vars) = some v → S.isUndef v = false → Settable S p.st.mult v →
      Selects S p.st.mult v (T.vals S.J p.vars) (p.st.opts.map (·.sel)) := by
  intro p hv hu hs
  have hp : p = flush S T (after S T σ l) := by show run S T _ (l ++ [.flush]) = _; rw [run_append]; rfl
  have hv' : get "value" (T.attrsOf S.J (after S T σ l).vars) = some v := by rw [hp] at hv; exact hv
  have hn : get "value" (carry S.J (after S T σ l).st.attrs (T.attrsOf S.J (after S T σ l).vars)) = some v := by
    rw [get_carry, hv']; rfl
  have ha : applies S T (after S T σ l).st.attrs (carry S.J (after S T σ l).st.attrs (T.attrsOf S.J (after S T σ l).vars)) = true := by
    unfold applies
    rw [known_of_get hn hu, Bool.or_eq_true]
    rcases hc with hc | ⟨h1, h2⟩
    · left; rw [decide_eq_true_eq]; intro h; exact hc (known_some h.symm).1
    · right; simp [h1, Ne.symm h2]
  obtain ⟨w, h1, _, h3⟩ := update_applies S T (after S T σ l).vars (after S T σ l).st ha
  rw [hn] at h1; cases h1
  have h4 := selects_page S T σ (l ++ [.flush]) (m := p.st.mult) (v := v) (by
    show p.st.opts.map _ = wanted S p.st.mult v p.st.opts
    rw [hp] at hs ⊢; exact h3 hs)
  have h5 : p.seen = p.vars := by rw [hp]; rfl
  have h6 : (after S T σ (l ++ [.flush])).seen = p.vars := h5
  rw [h6] at h4; exact h4

/-- **html.select.value**, a value that becomes undefined after an update: in a `select` without `multiple` whose value was not
    undefined before, the flush selects the first option whose value is undefined, and none if there is none. The same holds for
    null when a spread attribute does not give the value any more. -/
theorem select_undefined (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) {w v : V}
    (hw : get "value" (after S T σ l).st.attrs = some w) (hwu : S.isUndef w = false) :
    let p := after S T σ (l ++ [.flush])
    p.st.mult = false →
      (get "value" (T.attrsOf S.J p.vars) = some v ∧ S.isUndef v = true ∨
        get "value" (T.attrsOf S.J p.vars) = none ∧ v = S.J.null ∧ w ≠ v) →
      Selects S false v (T.vals S.J p.vars) (p.st.opts.map (·.sel)) := by
  intro p hm hv
  have hp : p = flush S T (after S T σ l) := by show run S T _ (l ++ [.flush]) = _; rw [run_append]; rfl
  have hn : get "value" (carry S.J (after S T σ l).st.attrs (T.attrsOf S.J (after S T σ l).vars)) = some v := by
    rw [get_carry]; rw [hp] at hv
    rcases hv with ⟨hv, _⟩ | ⟨hv, h2, _⟩
    · rw [show get "value" (T.attrsOf S.J (after S T σ l).vars) = some v from hv]; rfl
    · rw [show get "value" (T.attrsOf S.J (after S T σ l).vars) = none from hv, hw, h2]; rfl
  have ha : applies S T (after S T σ l).st.attrs (carry S.J (after S T σ l).st.attrs (T.attrsOf S.J (after S T σ l).vars)) = true := by
    unfold applies
    rw [known_of_get hw hwu, Bool.or_eq_true]
    left; rw [decide_eq_true_eq]; intro h
    obtain ⟨h1, h2⟩ := known_some h
    rw [hn] at h1; cases h1
    rcases hv with ⟨_, h3⟩ | ⟨_, _, h3⟩
    · rw [hwu] at h3; cases h3
    · exact h3 rfl
  obtain ⟨x, h1, _, h3⟩ := update_applies S T (after S T σ l).vars (after S T σ l).st ha
  rw [hn] at h1; cases h1
  have hm' : (updateSel S T (after S T σ l).vars (after S T σ l).st).1.mult = false := by rw [hp] at hm; exact hm
  have h4 := selects_page S T σ (l ++ [.flush]) (m := false) (v := v) (by
    show p.st.opts.map _ = wanted S false v p.st.opts
    rw [hm'] at h3
    rw [hp]; exact h3 (fun h => by cases h))
  have h6 : (after S T σ (l ++ [.flush])).seen = p.vars := by show p.seen = p.vars; rw [hp]; rfl
  rw [h6] at h4; exact h4

/-- **html.select.value-update**, the options: in every run, whatever the user has selected, let the value of a `select` be given by
    an expression or a spread attribute, and let the tick change the value or the options (options added, removed, moved or given
    another value: `changed`), or a change of them be pending. Then after the tick the options are selected that match the current
    value `v`; with `multiple`, if `v` is an array. -/
theorem select_options {S : SelOps V} (L : Laws S) {T : SelT V} (hk : Keyed T) (hl : T.live = true) (σ : Store V) (l : List (Step V))
    {v : V}
    (hc : get "value" (after S T σ l).st.attrs ≠ some v ∨
      (after S T σ l).st.opts.map (·.key) ≠ (T.opts (after S T σ l).vars).map (·.1) ∨
      T.vals S.J (after S T σ l).seen ≠ T.vals S.J (after S T σ l).vars) :
    let p := after S T σ (l ++ [.tick])
    get "value" (T.attrsOf S.J p.vars) = some v → S.isUndef v = false → Settable S p.st.mult v →
      Selects S p.st.mult v (T.vals S.J p.vars) (p.st.opts.map (·.sel)) := by
  intro p hv hu hs
  have hvars : p.vars = (after S T σ l).vars := by show (run S T _ _).vars = _; rw [run_append]; rfl
  have hseen : p.seen = p.vars := by show (run S T _ _).seen = (run S T _ _).vars; rw [run_append]; rfl
  have hv' : get "value" (T.attrsOf S.J (after S T σ l).vars) = some v := by rw [← hvars]; exact hv
  have h1 := tick_matches (S := S) hk hl σ l (by
    rcases hc with hc | hc
    · left
      have hn : get "value" (carry S.J (after S T σ l).st.attrs (T.attrsOf S.J (after S T σ l).vars)) = some v := by
        rw [get_carry, hv']; rfl
      unfold applies
      rw [known_of_get hn hu, Bool.or_eq_true]
      left; rw [decide_eq_true_eq]; intro h; exact hc (known_some h.symm).1
    · right
      unfold changed
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      have e1 : (render S.J (after S T σ l).st.opts (T.opts (after S T σ l).vars)).map (·.key) =
          (T.opts (after S T σ l).vars).map (·.1) := by
        have := congrArg (List.map (·.key)) (render_fix S.J (after S T σ l).st.opts (T.opts (after S T σ l).vars))
        rw [List.map_map, List.map_map] at this; exact this
      have e2 : (render S.J (after S T σ l).st.opts (T.opts (after S T σ l).vars)).map (·.ov S.J) =
          T.vals S.J (after S T σ l).vars := by
        have := congrArg (List.map (·.ov S.J)) (render_fix S.J (after S T σ l).st.opts (T.opts (after S T σ l).vars))
        rw [List.map_map, List.map_map] at this; exact this
      rw [e1, e2, (seen_ov S T σ l).2]; exact hc)
    v (cur_seen L hl σ (l ++ [.tick]) (by rw [show (after S T σ (l ++ [.tick])).seen = p.vars from hseen]; exact hv) hu) hs
  have h2 := selects_page S T σ (l ++ [.tick]) h1
  rw [show (after S T σ (l ++ [.tick])).seen = p.vars from hseen] at h2; exact h2

/-- **The selection in every run of a program without a choice of the user** (`value_always` on the values of the template). -/
theorem select_always {S : SelOps V} (L : Laws S) {T : SelT V} (hk : Keyed T) (hl : T.live = true) {m : Bool}
    (hm : ∀ σ, multOf S.J (T.attrsOf S.J σ) = m) (σ : Store V) (l : List (Step V)) (hq : l.all Step.quiet = true) (v : V) :
    let p := after S T σ (l ++ [.tick])
    get "value" (T.attrsOf S.J p.vars) = some v → S.isUndef v = false → Settable S m v →
      Selects S m v (T.vals S.J p.vars) (p.st.opts.map (·.sel)) := by
  intro p h1 h2 h3
  have h := selects_page S T σ (l ++ [.tick]) (value_always L hk hl hm σ l hq v h1 h2 h3)
  have hseen : (after S T σ (l ++ [.tick])).seen = p.vars := by show (run S T _ _).seen = (run S T _ _).vars; rw [run_append]; rfl
  rw [hseen] at h; exact h

/-! ## Values that select nothing -/

/-- The selection that the options `ts` of the template have if no value is applied and `multiple` is present: an option that was
    there before keeps its selectedness, and a new one is selected by its `selected` attribute (HTML). -/
def keptSel (old : List (Opt V)) (ts : List (V × OptT V)) : List Bool :=
  ts.map (fun kt => match old.find? (fun o => o.key = kt.1) with | some o => o.sel | none => kt.2.selAttr)

theorem render_sel_kept (J : JsOps V) (old : List (Opt V)) (ts : List (V × OptT V)) : (render J old ts).map (·.sel) = keptSel old ts := by
  unfold render keptSel; rw [List.map_map]
  refine List.map_congr_left (fun kt _ => ?_)
  simp only [Function.comp_apply]
  cases old.find? (fun o => o.key = kt.1) <;> rfl

theorem defaulted_multiple (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (String × V)) (s : SelSt V) (hm : multOf S.J l = true) :
    (defaulted S T σ l s).map (·.sel) = keptSel s.opts (T.opts σ) := by
  rw [defaulted_sel, hm, ← render_sel_kept S.J]
  unfold listed askReset; simp [arrive_multiple]

omit [DecidableEq V] in
theorem select_nullish (S : SelOps V) (v : V) (mt : Bool) (os : List (Opt V)) (h : S.J.nullish v = true) :
    selectOptions S true v mt os = (os, false) := by unfold selectOptions; simp [h]

omit [DecidableEq V] in
theorem select_invalid (S : SelOps V) (v : V) (mt : Bool) (os : List (Opt V)) (h : S.J.nullish v = false) (ha : S.isArr v = false) :
    selectOptions S true v mt os = (os, true) := by unfold selectOptions; simp [h, ha]

/-- The mount of a `select` with `multiple` and without a default value: the options are selected by their `selected` attributes
    unless a value is applied. -/
theorem mount_multiple (S : SelOps V) (T : SelT V) (σ : Store V) (hm : multOf S.J (T.attrsOf S.J σ) = true)
    (hd : get "defaultValue" (T.attrsOf S.J σ) = none) :
    mountSel S T σ = (⟨(withValue S true true (known S (T.attrsOf S.J σ)) ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2))).1, true,
      T.attrsOf S.J σ, if T.live then known S (T.attrsOf S.J σ) else none, false⟩,
      (withValue S true true (known S (T.attrsOf S.J σ)) ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2))).2) := by
  unfold mountSel withDflt askReset; dsimp only; rw [hm, hd]; rfl

/-- **html.select.multiple-nullish**, initially: a `select` with `multiple` whose value is undefined or null, or that has none,
    keeps the selection that its options have by their `selected` attributes, and there is no warning. -/
theorem multiple_nullish_initial (S : SelOps V) (T : SelT V) (σ : Store V) (hm : multOf S.J (T.attrsOf S.J σ) = true)
    (hd : get "defaultValue" (T.attrsOf S.J σ) = none) (hv : ∀ v, get "value" (T.attrsOf S.J σ) = some v → S.J.nullish v = true) :
    (mount S T σ).st.opts.map (·.sel) = (T.opts σ).map (·.2.selAttr) ∧ (mount S T σ).warns = 0 := by
  have h : withValue S true true (known S (T.attrsOf S.J σ)) ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)) =
      ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2), false) := by
    unfold withValue; split
    · rename_i v hk; exact select_nullish S v _ _ (hv v (known_some hk).1)
    · rfl
  unfold mount; dsimp only
  rw [mount_multiple S T σ hm hd, h]
  exact ⟨by rw [List.map_map]; rfl, rfl⟩

/-- **html.select.multiple-invalid**, initially: a value that is neither undefined, null nor an array changes nothing in the
    selection of a `select` with `multiple`, and the warning is emitted, once. -/
theorem multiple_invalid_initial (S : SelOps V) (T : SelT V) (σ : Store V) (hm : multOf S.J (T.attrsOf S.J σ) = true)
    (hd : get "defaultValue" (T.attrsOf S.J σ) = none) {v : V} (hv : get "value" (T.attrsOf S.J σ) = some v)
    (hu : S.isUndef v = false) (hn : S.J.nullish v = false) (ha : S.isArr v = false) :
    (mount S T σ).st.opts.map (·.sel) = (T.opts σ).map (·.2.selAttr) ∧ (mount S T σ).warns = 1 := by
  have h : withValue S true true (known S (T.attrsOf S.J σ)) ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)) =
      ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2), true) := by
    rw [known_of_get hv hu]; exact select_invalid S v _ _ hn ha
  unfold mount; dsimp only
  rw [mount_multiple S T σ hm hd, h]
  exact ⟨by rw [List.map_map]; rfl, rfl⟩

/-- An attribute that the template has in no state is never there. -/
theorem attr_never (S : SelOps V) (T : SelT V) {n : String} (h : ∀ σ, get n (T.attrsOf S.J σ) = none) (σ : Store V) (l : List (Step V)) :
    get n (after S T σ l).st.attrs = none := by
  refine run_inv (fun p => get n p.st.attrs = none) (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun p hp => ?_) (fun p hp => ?_)
    l _ (h σ)
  · show get n (carry S.J p.st.attrs _) = none; rw [get_carry, h, hp]; rfl
  · show get n (observe S T p.st).1.attrs = none; rw [(observe_frame S T p.st).1]; exact hp

/-- A flush and the microtask after it in a `select` with `multiple` whose value `v` selects nothing: the selection is kept, and
    the warnings are those of SelectOptions for `v`. -/
theorem multiple_step {S : SelOps V} (L : Laws S) {T : SelT V} (hd : ∀ σ, get "defaultValue" (T.attrsOf S.J σ) = none) (σ : Store V)
    (l : List (Step V)) (hp : (after S T σ l).st.pend = false) {v : V} {w : Bool}
    (hw : ∀ mt os, selectOptions S true v mt os = (os, w)) :
    let p := after S T σ l
    let q := after S T σ (l ++ [.tick])
    get "value" (T.attrsOf S.J p.vars) = some v → multOf S.J (T.attrsOf S.J p.vars) = true →
      q.st.opts.map (·.sel) = keptSel p.st.opts (T.opts p.vars) ∧ p.warns ≤ q.warns ∧
      (w = false → q.warns = p.warns) ∧ (w = true → S.isUndef v = false → get "value" p.st.attrs ≠ some v → p.warns < q.warns) := by
  intro p q hv hm
  have hq : q = micro S T (flush S T (micro S T p)) := by show run S T _ (l ++ [.tick]) = _; rw [run_append]; rfl
  have hmi : micro S T p = p := by
    have : observe S T p.st = (p.st, false) := by unfold observe; rw [ite_eq_right (by rw [hp]; simp)]
    unfold micro; rw [this]; rfl
  rw [hmi] at hq
  have hn : get "value" (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = some v := by rw [get_carry, hv]; rfl
  have hmc : multOf S.J (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = true := by
    unfold multOf at hm ⊢
    cases hg : get "multiple" (T.attrsOf S.J p.vars) with
    | none => rw [hg] at hm; cases hm
    | some x => rw [hg] at hm; rw [get_carry, hg]; exact hm
  -- the flush
  have hfo : (flush S T p).st.opts = defaulted S T p.vars (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) p.st ∧
      (flush S T p).warns = if applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) && w then p.warns + 1 else p.warns := by
    unfold flush updateSel; dsimp only
    cases applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) with
    | false => simp
    | true => rw [hn, hmc]; unfold withValue; simp [hw]
  -- the microtask
  have hap : flush S T p = after S T σ (l ++ [.flush]) := by show _ = run S T _ (l ++ [.flush]); rw [run_append]; rfl
  have hdn : get "defaultValue" (flush S T p).st.attrs = none := by rw [hap]; exact attr_never S T hd σ _
  have hat := attrs_after L T σ (l ++ [.flush])
  rw [← hap] at hat
  have hcur : (flush S T p).st.cur = none ∨ (flush S T p).st.cur = some v := by
    cases hl : T.live with
    | false => exact .inl (hat.dead hl)
    | true => rcases hat.cur hl with ⟨h, _⟩ | ⟨_, h⟩
              · exact .inl h
              · exact .inr (h.trans hn)
  have hob : ∃ b : Bool, (observe S T (flush S T p).st).1.opts = (flush S T p).st.opts ∧ (observe S T (flush S T p).st).2 = (b && w) := by
    unfold observe
    split
    · dsimp only
      have h1 : withDflt S (flush S T p).st.mult T.size1 false (flush S T p).st.attrs (flush S T p).st.opts = (flush S T p).st.opts := by
        unfold withDflt; rw [hdn]
      have h2 : (flush S T p).st.mult = true := hmc
      rw [h1, h2]; unfold withValue
      rcases hcur with h | h
      · rw [h]; exact ⟨false, rfl, rfl⟩
      · rw [h]; dsimp only; rw [hw]; exact ⟨true, rfl, by simp⟩
    · exact ⟨false, rfl, rfl⟩
  obtain ⟨b, g1, g2⟩ := hob
  have hqw : q.warns = if b && w then (flush S T p).warns + 1 else (flush S T p).warns := by
    rw [hq]; unfold micro; dsimp only; rw [g2]
  refine ⟨?_, ?_, fun hw' => ?_, fun hw' hu hc => ?_⟩
  · rw [hq]; show (observe S T (flush S T p).st).1.opts.map _ = _
    rw [g1, hfo.1]; exact defaulted_multiple S T _ _ _ hmc
  · rw [hqw, hfo.2]; split <;> split <;> omega
  · rw [hqw, hfo.2, hw']; simp
  · have ha : applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = true := by
      unfold applies; rw [known_of_get hn hu, Bool.or_eq_true]
      left; rw [decide_eq_true_eq]; intro h; exact hc (known_some h.symm).1
    rw [hqw, hfo.2, ha, hw']; simp only [Bool.and_true, ite_true]; split <;> omega

/-- **html.select.multiple-nullish**, updates: in every run of a `select` with `multiple` and without a default value, from a page
    where no change of the options is pending, a tick to a state in which the value is undefined or null keeps the selection:
    each option that stays keeps its selectedness, and a new one is selected by its `selected` attribute. There is no
    warning. -/
theorem multiple_nullish {S : SelOps V} (L : Laws S) {T : SelT V} (hd : ∀ σ, get "defaultValue" (T.attrsOf S.J σ) = none) (σ : Store V)
    (l : List (Step V)) (hp : (after S T σ l).st.pend = false) {v : V} (hn : S.J.nullish v = true) :
    let p := after S T σ l
    let q := after S T σ (l ++ [.tick])
    get "value" (T.attrsOf S.J p.vars) = some v → multOf S.J (T.attrsOf S.J p.vars) = true →
      q.st.opts.map (·.sel) = keptSel p.st.opts (T.opts p.vars) ∧ q.warns = p.warns := by
  intro p q h1 h2
  obtain ⟨g1, _, g2, _⟩ := multiple_step L hd σ l hp (fun mt os => select_nullish S v mt os hn) h1 h2
  exact ⟨g1, g2 rfl⟩

/-- **html.select.multiple-invalid**, updates: likewise for a value that is neither undefined, null nor an array; when the value
    changes to it, the warning is emitted. -/
theorem multiple_invalid {S : SelOps V} (L : Laws S) {T : SelT V} (hd : ∀ σ, get "defaultValue" (T.attrsOf S.J σ) = none) (σ : Store V)
    (l : List (Step V)) (hp : (after S T σ l).st.pend = false) {v : V} (hn : S.J.nullish v = false) (ha : S.isArr v = false) :
    let p := after S T σ l
    let q := after S T σ (l ++ [.tick])
    get "value" (T.attrsOf S.J p.vars) = some v → multOf S.J (T.attrsOf S.J p.vars) = true →
      q.st.opts.map (·.sel) = keptSel p.st.opts (T.opts p.vars) ∧ (get "value" p.st.attrs ≠ some v → p.warns < q.warns) := by
  intro p q h1 h2
  obtain ⟨g1, _, _, g2⟩ := multiple_step L hd σ l hp (fun mt os => select_invalid S v mt os hn ha) h1 h2
  refine ⟨g1, g2 rfl ?_⟩
  cases hu : S.isUndef v with
  | false => rfl
  | true => rw [L.undef_nullish v hu] at hn; cases hn

/-! ## A select without a value -/

/-- No value counts in any state: the attributes and the spread attributes never give one, or always an undefined one. -/
def NoValue (S : SelOps V) (T : SelT V) : Prop :=
  (∀ σ, get "value" (T.attrsOf S.J σ) = none) ∨ ∀ σ, ∃ v, get "value" (T.attrsOf S.J σ) = some v ∧ S.isUndef v = true

/-- The template never gives a default value. -/
def NoDefault (S : SelOps V) (T : SelT V) : Prop := ∀ σ, get "defaultValue" (T.attrsOf S.J σ) = none

omit [DecidableEq V] in
theorem known_undef {S : SelOps V} {l : List (String × V)} (h : get "value" l = none ∨ ∃ v, get "value" l = some v ∧ S.isUndef v = true) :
    known S l = none := by
  unfold known
  rcases h with h | ⟨v, h, hu⟩ <;> rw [h]
  · rfl
  · simp [Option.filter, hu]

/-- What stays true in a run without a value: none counts, and none is remembered. -/
theorem noValue_after {S : SelOps V} {T : SelT V} (h : NoValue S T) (σ : Store V) (l : List (Step V)) :
    known S (after S T σ l).st.attrs = none ∧ (after S T σ l).st.cur = none ∧
      (∀ σ', known S (carry S.J (after S T σ l).st.attrs (T.attrsOf S.J σ')) = none) := by
  have key : ∀ (prev : List (String × V)), ((∀ σ, get "value" (T.attrsOf S.J σ) = none) → get "value" prev = none) → ∀ σ',
      known S (carry S.J prev (T.attrsOf S.J σ')) = none ∧
      ((∀ σ, get "value" (T.attrsOf S.J σ) = none) → get "value" (carry S.J prev (T.attrsOf S.J σ')) = none) := by
    intro prev hp σ'
    refine ⟨known_undef ?_, fun h1 => by rw [get_carry, h1, hp h1]; rfl⟩
    rw [get_carry]
    rcases h with h | h
    · left; rw [h, hp h]; rfl
    · obtain ⟨v, h1, h2⟩ := h σ'
      right; exact ⟨v, by rw [h1]; rfl, h2⟩
  have hinv := run_inv (S := S) (T := T) (fun p => known S p.st.attrs = none ∧ p.st.cur = none ∧
      ((∀ σ, get "value" (T.attrsOf S.J σ) = none) → get "value" p.st.attrs = none)) (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
    (fun p ⟨h1, h2, h3⟩ => ?_) (fun p ⟨h1, h2, h3⟩ => ?_) l (mount S T σ) ?_
  · obtain ⟨h1, h2, h3⟩ := hinv
    exact ⟨h1, h2, fun σ' => (key _ h3 σ').1⟩
  · obtain ⟨g1, g2⟩ := key _ h3 p.vars
    refine ⟨g1, ?_, g2⟩
    unfold flush updateSel; dsimp only
    have : applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = false := by unfold applies; rw [g1, h1]; simp
    rw [this]; simpa using h2
  · obtain ⟨g1, _, g3, _⟩ := observe_frame S T p.st
    exact ⟨by show known S (observe S T p.st).1.attrs = none; rw [g1]; exact h1, g3.trans h2,
      fun h => by show get _ (observe S T p.st).1.attrs = none; rw [g1]; exact h3 h⟩
  · have hk : known S (T.attrsOf S.J σ) = none := known_undef (h.imp (fun h => h σ) (fun h => h σ))
    refine ⟨hk, ?_, fun h => h σ⟩
    show (if T.live then known S (T.attrsOf S.J σ) else none) = none
    rw [hk]; simp

/-- **html.select.spread**, no value: let the evaluated attributes of a `select` have in no state a `value` property, or in every
    state one that is undefined, and no `defaultValue`. Then in every run the selection is the one that its options, their
    `selected` attributes, the host and the user give: at the mount `askReset` of the created options; an update keeps it on
    the options that stay (`render`), and the host's algorithm runs only when options are added, removed or moved, or the
    `multiple` attribute changes; a new option with the `selected` attribute then deselects the others (`arrive`). -/
theorem no_value {S : SelOps V} {T : SelT V} (h : NoValue S T) (hd : NoDefault S T) (σ : Store V) (l : List (Step V)) :
    (mount S T σ).st.opts = askReset (multOf S.J (T.attrsOf S.J σ)) T.size1 ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)) ∧
    (let p := after S T σ l
     let q := after S T σ (l ++ [.tick])
     q.st.opts = (if moved p.st.opts (T.opts p.vars) || q.st.mult != p.st.mult then
       askReset q.st.mult T.size1 (arrive q.st.mult p.st.opts (render S.J p.st.opts (T.opts p.vars))) else render S.J p.st.opts (T.opts p.vars)) ∧
     q.warns = p.warns) := by
  constructor
  · unfold mount mountSel withDflt withValue; dsimp only
    rw [hd σ, known_undef (h.imp (fun h => h σ) (fun h => h σ))]
  · intro p q
    have hob : ∀ (l : List (Step V)), (observe S T (after S T σ l).st) = ({ (after S T σ l).st with pend := false }, false) := by
      intro l
      unfold observe; split
      · unfold withDflt withValue; dsimp only
        rw [attr_never S T hd σ l, (noValue_after h σ l).2.1]
      · rename_i hp
        have : (after S T σ l).st.pend = false := by simpa using hp
        generalize (after S T σ l).st = s at this
        cases s; cases this; rfl
    have hq : q = micro S T (flush S T (micro S T p)) := by show run S T _ (l ++ [.tick]) = _; rw [run_append]; rfl
    have hmi : micro S T p = { p with st := { p.st with pend := false } } := by
      unfold micro; rw [show observe S T p.st = _ from hob l]; rfl
    have hap : applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = false := by
      unfold applies; rw [(noValue_after h σ l).2.2 p.vars, (noValue_after h σ l).1]; simp
    have hdf : ∀ o, get "defaultValue" (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = o → o = none := by
      intro o ho; rw [← ho, get_carry, hd, attr_never S T hd σ l]; rfl
    have hfl : flush S T (micro S T p) = ⟨p.vars, p.vars,
        ⟨listed S T p.vars (multOf S.J (carry S.J p.st.attrs (T.attrsOf S.J p.vars))) p.st,
          multOf S.J (carry S.J p.st.attrs (T.attrsOf S.J p.vars)), carry S.J p.st.attrs (T.attrsOf S.J p.vars), p.st.cur,
          changed S.J p.st.opts (render S.J p.st.opts (T.opts p.vars))⟩, p.warns⟩ := by
      rw [hmi]; unfold flush updateSel; dsimp only
      rw [hap]
      simp only [Bool.and_false, Bool.false_eq_true, ite_false, Bool.false_or]
      congr 1
      congr 1
      unfold defaulted withDflt; dsimp only
      rw [hdf _ rfl]
      split <;> rfl
    have h3 : (flush S T (micro S T p)).st.attrs = carry S.J p.st.attrs (T.attrsOf S.J p.vars) := by rw [hfl]
    have h4 : (flush S T (micro S T p)).st.cur = none := by rw [hfl]; exact (noValue_after h σ l).2.1
    have hob2 : observe S T (flush S T (micro S T p)).st = ({ (flush S T (micro S T p)).st with pend := false }, false) := by
      unfold observe; split
      · unfold withDflt withValue; dsimp only
        rw [h3, hdf _ rfl, h4]
      · rename_i hp
        have : (flush S T (micro S T p)).st.pend = false := by simpa using hp
        generalize (flush S T (micro S T p)).st = s at this
        cases s; cases this; rfl
    rw [hq]; unfold micro at *; rw [hob2]
    rw [hfl]
    exact ⟨rfl, rfl⟩

/-- **html.select.multiple-dynamic**, the initial selection: two templates with the same options whose attributes give, in the state
    `σ`, the same value, the same default value and the same `multiple` have the same options and the same selection after the
    mount, whether `multiple` is text, a flag, an expression or a property of a spread attribute. -/
theorem multiple_same (S : SelOps V) (T T' : SelT V) (σ : Store V) (ho : T.opts σ = T'.opts σ) (hz : T.size1 = T'.size1)
    (hm : multOf S.J (T.attrsOf S.J σ) = multOf S.J (T'.attrsOf S.J σ))
    (hv : known S (T.attrsOf S.J σ) = known S (T'.attrsOf S.J σ))
    (hd : get "defaultValue" (T.attrsOf S.J σ) = get "defaultValue" (T'.attrsOf S.J σ)) :
    (mount S T σ).st.opts = (mount S T' σ).st.opts ∧ (mount S T σ).warns = (mount S T' σ).warns := by
  unfold mount mountSel withDflt; dsimp only; rw [ho, hz, hm, hv, hd]; exact ⟨rfl, rfl⟩

/-- **html.select.multiple-dynamic**, a truthy `multiple` without a value and a default value: every option with the `selected`
    attribute is selected, and no other. -/
theorem multiple_initial (S : SelOps V) (T : SelT V) (σ : Store V) (hm : multOf S.J (T.attrsOf S.J σ) = true)
    (hd : get "defaultValue" (T.attrsOf S.J σ) = none) (hv : known S (T.attrsOf S.J σ) = none) :
    (mount S T σ).st.opts.map (·.sel) = (T.opts σ).map (·.2.selAttr) := by
  unfold mount; dsimp only; rw [mount_multiple S T σ hm hd, hv]; unfold withValue; rw [List.map_map]; rfl

omit [DecidableEq V] in
theorem selectFirst_only {os : List (Opt V)} (hn : os.any (·.sel) = false) {j : Nat} {o : Opt V} (h : (selectFirst os)[j]? = some o)
    (hs : o.sel = true) : (∀ i o', i < j → os[i]? = some o' → o'.disabled = true ∨ o'.grpDisabled = true) ∧
      o.disabled = false ∧ o.grpDisabled = false := by
  induction os generalizing j with
  | nil => cases h
  | cons a os ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at hn
    unfold selectFirst at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
      cases j with
      | zero => cases h; exact ⟨fun i _ hi => absurd hi (Nat.not_lt_zero _), he⟩
      | succ j =>
        rw [List.getElem?_cons_succ] at h
        have := List.any_eq_false.mp hn.2 o (List.mem_of_getElem? h)
        exact absurd hs this
    · rename_i he
      cases j with
      | zero => cases h; rw [hn.1] at hs; cases hs
      | succ j =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨h1, h2⟩ := ih hn.2 h
        refine ⟨fun i o' hi ho' => ?_, h2⟩
        cases i with
        | zero =>
          cases ho'
          cases hd : a.disabled with
          | true => exact .inl rfl
          | false => cases hg : a.grpDisabled with
                     | true => exact .inr rfl
                     | false => simp [hd, hg] at he
        | succ i => exact h1 i o' (by omega) (by simpa using ho')

/-- **html.select.multiple-dynamic**, a later change of `multiple` to `m`, in a `select` without a value and a default value whose
    options stay: if `m` is truthy, the selection stays as it is, whatever `selected` attributes the options have; if it is falsy, the
    host keeps one of the selected options, and only if none was selected it selects an option, the first one that is enabled
    (HTML), again whatever the `selected` attributes are. -/
theorem multiple_later {S : SelOps V} {T : SelT V} (hk : Keyed T) (h : NoValue S T) (hd : NoDefault S T) (σ : Store V) (l : List (Step V)) :
    let p := after S T σ l
    let q := after S T σ (l ++ [.tick])
    p.st.opts.map (·.key) = (T.opts p.vars).map (·.1) →
      (q.st.mult = true → q.st.opts.map (·.sel) = p.st.opts.map (·.sel)) ∧
      (∀ j : Nat, ∀ o, q.st.opts[j]? = some o → o.sel = true →
        (∃ o', p.st.opts[j]? = some o' ∧ o'.sel = true) ∨
        ((∀ o' ∈ p.st.opts, o'.sel = false) ∧ o.disabled = false ∧ o.grpDisabled = false ∧
          ∀ i o', i < j → q.st.opts[i]? = some o' → o'.disabled = true ∨ o'.grpDisabled = true)) := by
  intro p q hs
  have hm : moved p.st.opts (T.opts p.vars) = false := by unfold moved; rw [hs]; simp
  have h1 := ((no_value h hd σ l).2).1
  have h2 := render_kept S.J hm (hk p.vars)
  have hj : ∀ j : Nat, ∀ o, (render S.J p.st.opts (T.opts p.vars))[j]? = some o → o.sel = true → ∃ o', p.st.opts[j]? = some o' ∧ o'.sel = true := by
    intro j o ho hos
    have := congrArg (fun l => l[j]?) h2
    simp only [List.getElem?_map, ho, Option.map_some] at this
    cases ho' : p.st.opts[j]? with
    | none => rw [ho'] at this; cases this
    | some o' => rw [ho'] at this; exact ⟨o', rfl, by have h9 : o.sel = o'.sel := Option.some.inj this; rw [← h9]; exact hos⟩
  rw [render_arrive S.J _ hm] at h1
  have h1' : q.st.opts = _ := h1
  constructor
  · intro hq
    rw [h1', hq, show askReset true T.size1 (render S.J p.st.opts (T.opts p.vars)) = render S.J p.st.opts (T.opts p.vars) from rfl]
    split <;> exact h2
  · intro j o ho hos
    rw [h1'] at ho
    split at ho
    · unfold askReset at ho
      split at ho
      · exact .inl (hj j o ho hos)
      · split at ho
        · left
          have hkl : ∀ (os : List (Opt V)) (j : Nat) o, (keepLast os)[j]? = some o → o.sel = true → os[j]? = some o := by
            intro os
            induction os with
            | nil => intro j o h; cases h
            | cons a os ih =>
              intro j o h hs
              unfold keepLast at h
              cases j with
              | zero =>
                rw [List.getElem?_cons_zero] at h ⊢
                split at h
                · cases h; cases hs
                · exact h
              | succ j => exact ih j o (by simpa using h) hs
          exact hj j o (hkl _ j o ho hos) hos
        · rename_i hns
          have hns' : (render S.J p.st.opts (T.opts p.vars)).any (·.sel) = false := by simpa using hns
          split at ho
          · right
            obtain ⟨g1, g2, g3⟩ := selectFirst_only hns' ho hos
            refine ⟨fun o' ho' => ?_, g2, g3, fun i o' hi ho' => ?_⟩
            · have h5 : o'.sel ∈ (render S.J p.st.opts (T.opts p.vars)).map (·.sel) := by rw [h2]; exact List.mem_map_of_mem ho'
              obtain ⟨o2, h6, h7⟩ := List.mem_map.mp h5
              have := List.any_eq_false.mp hns' o2 h6
              rw [← h7]; simpa using this
            · have hco := congrArg (fun l => l[i]?) (selectFirst_core (render S.J p.st.opts (T.opts p.vars)))
              have ho2 : (selectFirst (render S.J p.st.opts (T.opts p.vars)))[i]? = some o' := by
                rw [h1'] at ho'
                rw [ite_eq_left (show (moved p.st.opts (T.opts p.vars) || q.st.mult != p.st.mult) = true by assumption)] at ho'
                unfold askReset at ho'
                rw [ite_eq_right (show ¬ q.st.mult = true by assumption), ite_eq_right hns,
                  ite_eq_left (show T.size1 = true by assumption)] at ho'
                exact ho'
              simp only [List.getElem?_map, ho2, Option.map_some] at hco
              cases h8 : (render S.J p.st.opts (T.opts p.vars))[i]? with
              | none => rw [h8] at hco; cases hco
              | some o3 =>
                rw [h8] at hco
                have h9 := Option.some.inj hco
                have := g1 i o3 hi h8
                rw [show o'.disabled = o3.disabled from congrArg (·.disabled) h9, show o'.grpDisabled = o3.grpDisabled from congrArg (·.grpDisabled) h9]
                exact this
          · exact absurd hos (List.any_eq_false.mp hns' o (List.mem_of_getElem? ho))
    · exact .inl (hj j o ho hos)

/-! ## The DOM attributes -/

/-- **The attributes that a `select` element does not get** (html.select.value, html.select.default-value): neither `value` nor
    `defaultValue` is a DOM attribute, in any run; the others are there with the String of their last value, unless it is
    undefined or null. -/
theorem dom_attrs (J : JsOps V) (l : List (String × V)) :
    (∀ x ∈ domAttrs J l, x.1 ≠ "value" ∧ x.1 ≠ "defaultValue") ∧
    ∀ n s, notDom n = false → n ≠ "multiple" →
      ((n, s) ∈ domAttrs J l ↔ ∃ v, get n l = some v ∧ Pkg11Bindings05.attrText J v = some s) := by
  constructor
  · intro x hx
    unfold domAttrs at hx
    obtain ⟨n, h1, h2⟩ := List.mem_filterMap.mp hx
    have h3 := (List.mem_filter.mp h1).2
    have h4 : x.1 = n := by
      split at h2
      · split at h2
        · cases h2; rfl
        · cases h2
      · obtain ⟨s, _, h5⟩ := Option.map_eq_some_iff.mp h2; rw [← h5]
    rw [h4]; simpa [notDom] using h3
  · intro n s hn hm
    unfold domAttrs
    constructor
    · intro h
      obtain ⟨n', _, h2⟩ := List.mem_filterMap.mp h
      split at h2
      · split at h2
        · rename_i hh _
          exact absurd ((Prod.mk.inj (Option.some.inj h2)).1.symm.trans hh) hm
        · cases h2
      · obtain ⟨s', h3, h5⟩ := Option.map_eq_some_iff.mp h2
        cases h5
        obtain ⟨v, h6, h7⟩ := Option.bind_eq_some_iff.mp h3
        exact ⟨v, h6, h7⟩
    · rintro ⟨v, h1, h2⟩
      refine List.mem_filterMap.mpr ⟨n, List.mem_filter.mpr ⟨?_, by simp [hn]⟩, ?_⟩
      · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(n, v), get_mem h1, rfl⟩)
      · rw [ite_eq_right hm, h1]; simp [h2]

end

end SvelteRender.Pkg02Markup14
