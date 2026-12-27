/-
  Annex D.6 (SvelteRender), work package 02-markup-14: what a `select` keeps and what an insertion selects, for templates in which the
  attributes occur together (a value next to a default value, a dynamic `multiple` next to a default value, options with
  `selected` attributes of their own).

  * `multiple_nullish_flush`, `multiple_invalid_flush`: html.select.multiple-nullish, html.select.multiple-invalid, at each flush, for
    every template, also with a default value and while a change of the options is pending.
  * `multiple_change`: html.select.multiple-dynamic, a later change, for every template.
  * `select_options_undefined`: html.select.value-update, the options, while the value is one that has become undefined.
  * `inserted_selected`: html.select.spread, an inserted option with the `selected` attribute.
  * `default_marks_flush`: html.select.default-value, the marks after a flush. `default_initial_single`, `default_initial_multiple`: the
    initial selection, for options that may have `selected` attributes of their own.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-02-14.
-/
import SvelteRender.Pkg02Markup14Default

namespace SvelteRender.Pkg02Markup14

open SvelteRender.Pkg11Bindings05 (JsOps Store)
open SvelteRender.Pkg11Bindings06

variable {V : Type} [DecidableEq V]

theorem after_flush (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) :
    after S T σ (l ++ [.flush]) = flush S T (after S T σ l) := by
  show run S T _ (l ++ [.flush]) = _; rw [run_append]; rfl

/-! ## Values that select nothing, next to other attributes -/

/-- A flush of a `select` with `multiple` whose value `v` selects nothing. -/
theorem multiple_flush (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) {v : V} {w : Bool}
    (hw : ∀ mt os, selectOptions S true v mt os = (os, w)) :
    let p := after S T σ l
    let q := after S T σ (l ++ [.flush])
    get "value" (T.attrsOf S.J p.vars) = some v → multOf S.J (T.attrsOf S.J p.vars) = true →
      q.st.opts.map (·.sel) = keptSel p.st.opts (T.opts p.vars) ∧ (w = false → q.warns = p.warns) ∧
      (w = true → S.isUndef v = false → get "value" p.st.attrs ≠ some v → q.warns = p.warns + 1) := by
  intro p q hv hm
  have hq : q = flush S T p := after_flush S T σ l
  have hn : get "value" (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = some v := by rw [get_carry, hv]; rfl
  have hmc : multOf S.J (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = true := by
    unfold multOf at hm ⊢
    cases hg : get "multiple" (T.attrsOf S.J p.vars) with
    | none => rw [hg] at hm; cases hm
    | some x => rw [hg] at hm; rw [get_carry, hg]; exact hm
  have hfo : (flush S T p).st.opts = defaulted S T p.vars (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) p.st ∧
      (flush S T p).warns = if applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) && w then p.warns + 1 else p.warns := by
    unfold flush updateSel; dsimp only
    cases applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) with
    | false => simp
    | true => rw [hn, hmc]; unfold withValue; simp [hw]
  rw [hq]
  refine ⟨by rw [hfo.1]; exact defaulted_multiple S T _ _ _ hmc, fun h => by rw [hfo.2, h]; simp, fun h hu hc => ?_⟩
  have ha : applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = true := by
    unfold applies; rw [known_of_get hn hu, Bool.or_eq_true]
    left; rw [decide_eq_true_eq]; intro h; exact hc (known_some h.symm).1
  rw [hfo.2, ha, h]; rfl

/-- **html.select.multiple-nullish**, a flush: in every run of every template, also one with a default value, a flush of a `select` with
    `multiple` whose value is undefined or null keeps the selection on the options that stay, a new option is selected by its
    `selected` attribute, and there is no warning. -/
theorem multiple_nullish_flush (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) {v : V} (hn : S.J.nullish v = true) :
    let p := after S T σ l
    let q := after S T σ (l ++ [.flush])
    get "value" (T.attrsOf S.J p.vars) = some v → multOf S.J (T.attrsOf S.J p.vars) = true →
      q.st.opts.map (·.sel) = keptSel p.st.opts (T.opts p.vars) ∧ q.warns = p.warns := by
  intro p q h1 h2
  obtain ⟨g1, g2, _⟩ := multiple_flush S T σ l (fun mt os => select_nullish S v mt os hn) h1 h2
  exact ⟨g1, g2 rfl⟩

/-- **html.select.multiple-invalid**, a flush: likewise for a value that is neither undefined, null nor an array, and a flush in which
    the value changes to it emits the warning exactly once. -/
theorem multiple_invalid_flush {S : SelOps V} (L : Laws S) (T : SelT V) (σ : Store V) (l : List (Step V)) {v : V}
    (hn : S.J.nullish v = false) (ha : S.isArr v = false) :
    let p := after S T σ l
    let q := after S T σ (l ++ [.flush])
    get "value" (T.attrsOf S.J p.vars) = some v → multOf S.J (T.attrsOf S.J p.vars) = true →
      q.st.opts.map (·.sel) = keptSel p.st.opts (T.opts p.vars) ∧ (get "value" p.st.attrs ≠ some v → q.warns = p.warns + 1) := by
  intro p q h1 h2
  obtain ⟨g1, _, g2⟩ := multiple_flush S T σ l (fun mt os => select_invalid S v mt os hn ha) h1 h2
  refine ⟨g1, g2 rfl ?_⟩
  cases hu : S.isUndef v with
  | false => rfl
  | true => rw [L.undef_nullish v hu] at hn; cases hn

/-! ## A later change of `multiple` -/

omit [DecidableEq V] in
/-- The host's algorithm selects an option that was not selected only if none was. -/
theorem askReset_sel (m s : Bool) {os : List (Opt V)} {j : Nat} {o : Opt V} (h : (askReset m s os)[j]? = some o) (hs : o.sel = true) :
    (∃ o', os[j]? = some o' ∧ o'.sel = true) ∨ os.any (·.sel) = false := by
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
  unfold askReset at h
  split at h
  · exact .inl ⟨o, h, hs⟩
  · split at h
    · exact .inl ⟨o, hkl _ _ _ h hs, hs⟩
    · rename_i hn; exact .inr (by simpa using hn)

/-- **html.select.multiple-dynamic**, a later change, for every template, also one with a default value: a flush that applies no value and
    adds, removes and moves no option, whatever it does to the `multiple` attribute, keeps the selection if the element has the
    attribute afterwards; otherwise an option is selected afterwards only if it was before, or if none was (then it is the one that
    HTML selects, `multiple_later`). The options with the `selected` attribute are not selected again. -/
theorem multiple_change (S : SelOps V) {T : SelT V} (hk : Keyed T) (σ : Store V) (l : List (Step V)) :
    let p := after S T σ l
    let q := after S T σ (l ++ [.flush])
    p.st.opts.map (·.key) = (T.opts p.vars).map (·.1) →
      applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = false →
      (q.st.mult = true → q.st.opts.map (·.sel) = p.st.opts.map (·.sel)) ∧
      ∀ j : Nat, (q.st.opts.map (·.sel))[j]? = some true → (p.st.opts.map (·.sel))[j]? = some true ∨ ∀ b ∈ p.st.opts.map (·.sel), b = false := by
  intro p q h1 h2
  have hq : q = flush S T p := after_flush S T σ l
  have hm : moved p.st.opts (T.opts p.vars) = false := by unfold moved; rw [h1]; simp
  have h3 := render_kept S.J hm (hk p.vars)
  have h4 : q.st.opts.map (·.sel) = (listed S T p.vars q.st.mult p.st).map (·.sel) := by
    rw [hq]
    show (updateSel S T p.vars p.st).1.opts.map _ = _
    unfold updateSel; dsimp only; rw [h2]
    exact defaulted_sel S T p.vars _ p.st
  unfold listed at h4; dsimp only at h4; rw [render_arrive S.J _ hm] at h4
  constructor
  · intro hq'
    rw [h4, hq']; unfold askReset; simp only [ite_true, ite_self]; exact h3
  · intro j hj
    rw [h4] at hj
    split at hj
    · rw [List.getElem?_map] at hj
      obtain ⟨o, ho, hs⟩ := Option.map_eq_some_iff.mp hj
      rcases askReset_sel _ _ ho hs with ⟨o', g1, g2⟩ | g
      · left; rw [← h3, List.getElem?_map, g1]; exact congrArg some g2
      · right; intro b hb; rw [← h3] at hb
        obtain ⟨x, g1, rfl⟩ := List.mem_map.mp hb
        simpa using List.any_eq_false.mp g x g1
    · left; rw [← h3]; exact hj

/-! ## Options that change while the value is undefined -/

/-- Once a value has counted, the runtime remembers a value. -/
theorem cur_stays {S : SelOps V} {T : SelT V} (p : Pg V) (l : List (Step V)) (h : p.st.cur.isSome) : (run S T p l).st.cur.isSome := by
  have hf : ∀ p : Pg V, p.st.cur.isSome → (flush S T p).st.cur.isSome := by
    intro p h
    show ((if T.live && applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) then
      get "value" (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) else p.st.cur) : Option V).isSome = true
    split
    · rename_i hc; exact applies_isSome (Bool.and_eq_true _ _ ▸ hc).2
    · exact h
  exact run_inv (fun p => p.st.cur.isSome = true) (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) hf
    (fun p h => by show (observe S T p.st).1.cur.isSome = true; rw [(observe_frame S T p.st).2.2.1]; exact h) l p h

/-- **html.select.value-update**, the options, while the value is undefined: let the value of a `select` have been one that is not
    undefined after some run `l`, and let it be undefined after a further run `l'` and a tick that adds, removes or moves options or gives
    one another value. Then after the tick the first option whose value is undefined is selected, and none if there is none:
    neither the host nor the user nor a `selected` attribute counts. -/
theorem select_options_undefined {S : SelOps V} (L : Laws S) {T : SelT V} (hk : Keyed T) (hl : T.live = true) (σ : Store V)
    (l l' : List (Step V)) {w v : V} (hw : get "value" (after S T σ l).st.attrs = some w) (hwu : S.isUndef w = false)
    (hc : (after S T σ (l ++ l')).st.opts.map (·.key) ≠ (T.opts (after S T σ (l ++ l')).vars).map (·.1) ∨
      T.vals S.J (after S T σ (l ++ l')).seen ≠ T.vals S.J (after S T σ (l ++ l')).vars) :
    let q := after S T σ (l ++ l' ++ [.tick])
    get "value" (T.attrsOf S.J q.vars) = some v → S.isUndef v = true → q.st.mult = false →
      Selects S false v (T.vals S.J q.vars) (q.st.opts.map (·.sel)) := by
  intro q hv hu hm
  obtain ⟨t1, t2, _⟩ := tick_seen S T σ (l ++ l')
  have hseen : q.seen = q.vars := t2.trans t1.symm
  have h0 : (after S T σ l).st.cur.isSome := by
    rcases (attrs_after L T σ l).cur hl with ⟨_, h⟩ | ⟨h, _⟩
    · rw [known_of_get hw hwu] at h; cases h
    · exact h
  have h1 : q.st.cur.isSome := by
    show (run S T _ (l ++ l' ++ [.tick])).st.cur.isSome = true
    rw [List.append_assoc, run_append]; exact cur_stays _ _ h0
  have h2 : get "value" q.st.attrs = some v := attr_seen S T σ (l ++ l' ++ [.tick]) (by
    rw [show (after S T σ (l ++ l' ++ [.tick])).seen = q.vars from hseen]; exact hv)
  have h3 : q.st.cur = some v := by
    rcases (attrs_after L T σ (l ++ l' ++ [.tick])).cur hl with ⟨h, _⟩ | ⟨_, h⟩
    · rw [show q.st.cur = none from h] at h1; cases h1
    · exact h.trans h2
  have h4 := tick_matches (S := S) hk hl σ (l ++ l') (.inr (by
    unfold changed
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    have e1 : (render S.J (after S T σ (l ++ l')).st.opts (T.opts (after S T σ (l ++ l')).vars)).map (·.key) =
        (T.opts (after S T σ (l ++ l')).vars).map (·.1) := by
      have := congrArg (List.map (·.key)) (render_fix S.J (after S T σ (l ++ l')).st.opts (T.opts (after S T σ (l ++ l')).vars))
      rw [List.map_map, List.map_map] at this; exact this
    have e2 : (render S.J (after S T σ (l ++ l')).st.opts (T.opts (after S T σ (l ++ l')).vars)).map (·.ov S.J) =
        T.vals S.J (after S T σ (l ++ l')).vars := by
      have := congrArg (List.map (·.ov S.J)) (render_fix S.J (after S T σ (l ++ l')).st.opts (T.opts (after S T σ (l ++ l')).vars))
      rw [List.map_map, List.map_map] at this; exact this
    rw [e1, e2, (seen_ov S T σ (l ++ l')).2]; exact hc)) v h3 (fun h => by rw [show _ = false from hm] at h; cases h)
  rw [show (after S T σ (l ++ l' ++ [.tick])).st.mult = false from hm] at h4
  have h5 := selects_page S T σ (l ++ l' ++ [.tick]) h4
  rw [show (after S T σ (l ++ l' ++ [.tick])).seen = q.vars from hseen] at h5; exact h5

/-! ## An inserted option with the `selected` attribute -/

/-- **html.select.spread**, an option that is added later: in every run of a `select` without `multiple`, a value and a default value, let
    a tick add an option with the `selected` attribute. After the tick an option is selected, and it is one of the added options with
    this attribute, whatever was selected before (HTML). -/
theorem inserted_selected {S : SelOps V} {T : SelT V} (h : NoValue S T) (hd : NoDefault S T) (σ : Store V) (l : List (Step V)) {k : V}
    {t : OptT V} :
    let p := after S T σ l
    let q := after S T σ (l ++ [.tick])
    q.st.mult = false → (k, t) ∈ T.opts p.vars → k ∉ p.st.opts.map (·.key) → t.selAttr = true →
      (∃ o ∈ q.st.opts, o.sel = true) ∧ ∀ o ∈ q.st.opts, o.sel = true →
        ∃ kt ∈ T.opts p.vars, o.key = kt.1 ∧ kt.1 ∉ p.st.opts.map (·.key) ∧ kt.2.selAttr = true := by
  intro p q hm ht hk hs
  have hq : q.st.opts = _ := ((no_value h hd σ l).2).1
  have hmo : moved p.st.opts (T.opts p.vars) = true := by
    unfold moved
    have : p.st.opts.map (·.key) ≠ (T.opts p.vars).map (·.1) := fun e => hk (by rw [e]; exact List.mem_map.mpr ⟨_, ht, rfl⟩)
    simpa using this
  rw [show (after S T σ (l ++ [.tick])).st.mult = false from hm, show moved (after S T σ l).st.opts _ = true from hmo] at hq
  simp only [Bool.true_or, ite_true] at hq
  have hold : ∀ o : Opt V, p.st.opts.any (fun x => decide (x.key = o.key)) = true ↔ o.key ∈ p.st.opts.map (·.key) := by
    intro o; rw [List.any_eq_true, List.mem_map]; simp
  have hnew : mkOpt S.J k t ∈ render S.J p.st.opts (T.opts p.vars) := by
    unfold render
    refine List.mem_map.mpr ⟨(k, t), ht, ?_⟩
    have : p.st.opts.find? (fun o => o.key = k) = none := by
      rw [List.find?_eq_none]; intro o ho e; exact hk (List.mem_map.mpr ⟨o, ho, by simpa using e⟩)
    simp only [this]
  have hsrc : ∀ o ∈ render S.J p.st.opts (T.opts p.vars), o.sel = true → o.key ∉ p.st.opts.map (·.key) →
      ∃ kt ∈ T.opts p.vars, o.key = kt.1 ∧ kt.1 ∉ p.st.opts.map (·.key) ∧ kt.2.selAttr = true := by
    intro o ho hs hn
    unfold render at ho
    obtain ⟨kt, h1, h2⟩ := List.mem_map.mp ho
    split at h2
    · rename_i x hx
      exfalso; apply hn; rw [← h2]
      exact List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some hx, (by simpa using List.find?_some hx : x.key = kt.1)⟩
    · subst h2; exact ⟨kt, h1, rfl, hn, hs⟩
  have harr : arrive false p.st.opts (render S.J p.st.opts (T.opts p.vars)) = (render S.J p.st.opts (T.opts p.vars)).map
      (fun o => if p.st.opts.any (fun x => decide (x.key = o.key)) then o.off else o) := by
    unfold arrive
    rw [ite_eq_left]
    rw [Bool.not_false, Bool.true_and]
    refine List.any_eq_true.mpr ⟨_, hnew, ?_⟩
    have : p.st.opts.any (fun x => decide (x.key = (mkOpt S.J k t).key)) = false := by
      cases hc : p.st.opts.any (fun x => decide (x.key = (mkOpt S.J k t).key)) with
      | false => rfl
      | true => exact absurd ((hold _).mp hc) hk
    rw [this, show (mkOpt S.J k t).sel = true from hs]; rfl
  have hq' : q.st.opts = askReset false T.size1 (arrive false p.st.opts (render S.J p.st.opts (T.opts p.vars))) := hq
  have hany : (arrive false p.st.opts (render S.J p.st.opts (T.opts p.vars))).any (·.sel) = true := by
    rw [harr]
    refine List.any_eq_true.mpr ⟨mkOpt S.J k t, List.mem_map.mpr ⟨_, hnew, ?_⟩, hs⟩
    rw [ite_eq_right]; intro hc; exact hk ((hold _).mp hc)
  rw [hq']
  unfold askReset
  rw [ite_eq_right (by simp), ite_eq_left hany]
  constructor
  · rw [← keepLast_any] at hany
    obtain ⟨x, h3, h4⟩ := List.any_eq_true.mp hany
    exact ⟨x, h3, h4⟩
  · intro o ho hos
    have h1 := keepLast_mem ho hos
    rw [harr] at h1
    obtain ⟨x, h2, h3⟩ := List.mem_map.mp h1
    split at h3
    · subst h3; cases hos
    · rename_i hc
      subst h3
      exact hsrc x h2 hos (fun e => hc ((hold x).mpr e))

/-! ## The default value -/

/-- **html.select.default-value**, the marks after a flush: in every run, once a flush has run and no change of the options is waiting for
    its microtask, exactly the options that match the current default value `d` have the `selected` attribute. -/
theorem default_marks_flush (S : SelOps V) {T : SelT V} (hk : Keyed T) (σ : Store V) (l : List (Step V)) {d : V} :
    let q := after S T σ (l ++ [.flush])
    q.st.pend = false → get "defaultValue" (T.attrsOf S.J q.vars) = some d → dfltValid S q.st.mult d = true →
      ∀ o ∈ q.st.opts, (o.dflt = true ↔ if q.st.mult then S.J.nullish d = false ∧ S.J.includes d (o.ov S.J) = true
        else S.J.same (o.ov S.J) d = true) := by
  intro q hp hd hv o ho
  have hd' := attr_seen S T σ (l ++ [.flush]) (n := "defaultValue") (v := d) (by
    rw [show (after S T σ (l ++ [.flush])).seen = q.vars by show q.seen = q.vars; rw [show q = _ from after_flush S T σ l]; rfl]; exact hd)
  rcases marks_after S hk σ (l ++ [.flush]) d hd' hv with h | h
  · rw [show _ = false from hp] at h; cases h
  · have h4 : o.dflt = dfltMatch S q.st.mult d o := List.map_inj_left.mp h o ho
    rw [h4]; unfold dfltMatch
    split <;> simp

/-- The options that the mount of a `select` with the default value `d` and without a value gives. -/
theorem default_mounted (S : SelOps V) (T : SelT V) (σ : Store V) {d : V} (hd : get "defaultValue" (T.attrsOf S.J σ) = some d)
    (hv : known S (T.attrsOf S.J σ) = none) : (mount S T σ).st.opts = applyDefault S (multOf S.J (T.attrsOf S.J σ)) T.size1 false d
      (askReset (multOf S.J (T.attrsOf S.J σ)) T.size1 ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2))) := by
  show (mountSel S T σ).1.opts = _
  unfold mountSel withValue withDflt; dsimp only; rw [hv, hd]

/-- **html.select.default-value**, the initial selection with `multiple`, whatever `selected` attributes the template gives the
    options: exactly the options that the default value includes are selected. -/
theorem default_initial_multiple (S : SelOps V) (T : SelT V) (σ : Store V) {d : V} (hd : get "defaultValue" (T.attrsOf S.J σ) = some d)
    (hv : known S (T.attrsOf S.J σ) = none) (hm : multOf S.J (T.attrsOf S.J σ) = true) (hdv : dfltValid S true d = true) {j : Nat} {k : V}
    {t : OptT V} (hj : (T.opts σ)[j]? = some (k, t)) :
    ∃ o, (mount S T σ).st.opts[j]? = some o ∧ (o.sel = true ↔ S.J.nullish d = false ∧ S.J.includes d (optVal S.J t) = true) := by
  have h0 := default_mounted S T σ hd hv
  rw [hm] at h0
  have h1 : (askReset true T.size1 ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)))[j]? = some (mkOpt S.J k t) := by
    unfold askReset; rw [ite_eq_left rfl, List.getElem?_map, hj]; rfl
  obtain ⟨x, h2, h3⟩ := applyDefault_new_multiple S T.size1 d _ hdv h1
  refine ⟨x, by rw [h0]; exact h2, ?_⟩
  have hmt : dfltMatch S true d (mkOpt S.J k t) = (!S.J.nullish d && S.J.includes d (optVal S.J t)) := by unfold dfltMatch; rfl
  have h4 : x.sel = dfltMatch S true d (mkOpt S.J k t) := by
    rw [h3]; split
    · rename_i hc
      rcases hc with hc | hc
      · exact hc
      · cases hc
    · rfl
  rw [h4, hmt]; simp

omit [DecidableEq V] in
/-- If an option without the `selected` attribute that is not dirty matches the default value, exactly one option is selected after it has
    been applied, and that option matches. -/
theorem applyDefault_some (S : SelOps V) (s : Bool) (d : V) (os : List (Opt V)) {j : Nat} {o : Opt V} (hj : os[j]? = some o)
    (h1 : o.dflt = false) (h2 : o.dirty = false) (h3 : dfltMatch S false d o = true) :
    ∃ n, (∃ x, (applyDefault S false s false d os)[n]? = some x ∧ S.J.same (x.ov S.J) d = true) ∧
      ∀ (i : Nat) x, (applyDefault S false s false d os)[i]? = some x → (x.sel = true ↔ i = n) := by
  have hlast : ∀ (n : Nat) (j : Nat) o, os.length - j = n → os[j]? = some o → o.dflt = false → o.dirty = false → dfltMatch S false d o = true →
      ∃ (j : Nat) (o : Opt V), os[j]? = some o ∧ o.dflt = false ∧ o.dirty = false ∧ dfltMatch S false d o = true ∧
        ∀ i o', j < i → os[i]? = some o' → ¬ (o'.dflt = false ∧ o'.dirty = false ∧ dfltMatch S false d o' = true) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro j o hn a1 a2 a3 a4
      by_cases hex : ∃ (i : Nat) (o' : Opt V), j < i ∧ os[i]? = some o' ∧ (o'.dflt = false ∧ o'.dirty = false ∧ dfltMatch S false d o' = true)
      · obtain ⟨i, o', b1, b2, b3, b4, b5⟩ := hex
        have := (List.getElem?_eq_some_iff.mp b2).1
        exact ih (os.length - i) (by omega) i o' rfl b2 b3 b4 b5
      · exact ⟨j, o, a1, a2, a3, a4, fun i o' c1 c2 c3 => hex ⟨i, o', c1, c2, c3⟩⟩
  obtain ⟨n, x, a1, a2, a3, a4, a5⟩ := hlast _ j o rfl hj h1 h2 h3
  refine ⟨n, ?_, applyDefault_new S s d os a1 a2 a3 a4 a5⟩
  have hov := congrArg (fun l => l[n]?) (applyDefault_ov S false s false d os)
  simp only [List.getElem?_map, a1, Option.map_some] at hov
  cases hy : (applyDefault S false s false d os)[n]? with
  | none => rw [hy] at hov; cases hov
  | some y =>
    rw [hy] at hov
    refine ⟨y, rfl, ?_⟩
    rw [show y.ov S.J = x.ov S.J from Option.some.inj hov]
    unfold dfltMatch at a4; simpa using a4

/-- **html.select.default-value**, the initial selection without `multiple`, for options that may have `selected` attributes of their
    own: let an option match the default value `d`, and let either a matching option have no such attribute, or every option with the
    attribute match. Then an option is selected after the mount, and every selected option matches. (In the remaining case, where every
    matching option and also another one have the attribute, the host deselects the matching one before the attribute of the other is
    removed.) -/
theorem default_initial_single (S : SelOps V) (T : SelT V) (σ : Store V) {d : V} (hd : get "defaultValue" (T.attrsOf S.J σ) = some d)
    (hv : known S (T.attrsOf S.J σ) = none) (hm : multOf S.J (T.attrsOf S.J σ) = false)
    (he : ∃ kt ∈ T.opts σ, S.J.same (optVal S.J kt.2) d = true)
    (hs : (∃ kt ∈ T.opts σ, S.J.same (optVal S.J kt.2) d = true ∧ kt.2.selAttr = false) ∨
      ∀ kt ∈ T.opts σ, kt.2.selAttr = true → S.J.same (optVal S.J kt.2) d = true) :
    (∃ o ∈ (mount S T σ).st.opts, o.sel = true) ∧
      ∀ o ∈ (mount S T σ).st.opts, o.sel = true → S.J.same (o.ov S.J) d = true := by
  have h0 := default_mounted S T σ hd hv
  rw [hm] at h0
  by_cases hs' : ∃ kt ∈ T.opts σ, S.J.same (optVal S.J kt.2) d = true ∧ kt.2.selAttr = false
  · obtain ⟨⟨k, t⟩, h1, h2, h3⟩ := hs'
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h1
    have hr : ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2))[j]? = some (mkOpt S.J k t) := by rw [List.getElem?_map, hj]; rfl
    have g1 := congrArg (fun l => l[j]?) (askReset_core false T.size1 ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)))
    have g2 := congrArg (fun l => l[j]?) (askReset_dirty false T.size1 ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)))
    simp only [List.getElem?_map, hj, Option.map_some] at g1 g2
    cases ho : (askReset false T.size1 ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)))[j]? with
    | none => rw [ho] at g1; cases g1
    | some o =>
      rw [ho] at g1 g2
      have g3 : o.ov S.J = optVal S.J t := (ov_of_core S.J (o' := mkOpt S.J k t) (Option.some.inj g1)).trans rfl
      obtain ⟨n, ⟨x, a1, a2⟩, a3⟩ := applyDefault_some S T.size1 d _ ho ((dflt_of_core (Option.some.inj g1)).trans h3) (Option.some.inj g2)
        (by unfold dfltMatch; simp only [Bool.false_eq_true, ite_false]; rw [g3]; exact h2)
      rw [h0]
      refine ⟨⟨x, List.mem_of_getElem? a1, (a3 n x a1).mpr rfl⟩, fun y hy hys => ?_⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
      have := (a3 i y hi).mp hys
      subst this; rw [a1] at hi; cases hi; exact a2
  · -- the marks are already those of the default value
    have hall : ∀ kt ∈ T.opts σ, kt.2.selAttr = S.J.same (optVal S.J kt.2) d := by
      intro kt hkt
      have h1 := hs.resolve_left hs' kt hkt
      cases ha : kt.2.selAttr with
      | true => exact (h1 ha).symm
      | false =>
        cases hb : S.J.same (optVal S.J kt.2) d with
        | false => rfl
        | true => exact absurd ⟨kt, hkt, hb, ha⟩ hs'
    have hmk : MarksEq S false d ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)) := by
      unfold MarksEq; rw [List.map_map, List.map_map]
      refine List.map_congr_left (fun kt hkt => ?_)
      show kt.2.selAttr = dfltMatch S false d (mkOpt S.J kt.1 kt.2)
      rw [hall kt hkt]; rfl
    rw [applyDefault_id S false T.size1 d _ (hmk.core (askReset_core _ _ _))] at h0
    obtain ⟨kt, h1, h2⟩ := he
    have hany : ((T.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)).any (·.sel) = true :=
      List.any_eq_true.mpr ⟨_, List.mem_map_of_mem h1, (hall kt h1).trans h2⟩
    rw [h0]; unfold askReset; rw [ite_eq_right (by simp), ite_eq_left hany]
    constructor
    · rw [← keepLast_any] at hany
      obtain ⟨x, h3, h4⟩ := List.any_eq_true.mp hany
      exact ⟨x, h3, h4⟩
    · intro o ho hos
      obtain ⟨kt, h3, rfl⟩ := List.mem_map.mp (keepLast_mem ho hos)
      exact (hall kt h3).symm.trans hos

end SvelteRender.Pkg02Markup14
