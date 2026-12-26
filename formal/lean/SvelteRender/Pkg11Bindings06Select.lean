/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: the requirements of `bind:value` on a `select`.

  * `option_text_value` (bind.select.option-text-value), `change_event` (bind.select.change-event).
  * `multiple_match`, `multiple_change` (bind.select.multiple).
  * `multiple_invalid`, `multiple_invalid_mount` (bind.select.multiple-invalid).
  * `options_change` (bind.select.options-change).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06Settle

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit Err upd setEl setChecked toBound setVar)

variable {V : Type}

/-! ## Reading a selection -/

/-- What a search and a filter give depends only on the property and on the function of the result. -/
theorem find_congr {α : Type} (q : Opt V → Bool) (f : Opt V → α) {l l' : List (Opt V)}
    (h : l.map (fun o => (q o, f o)) = l'.map (fun o => (q o, f o))) :
    (l.find? q).map f = (l'.find? q).map f ∧ (l.filter q).map f = (l'.filter q).map f := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => exact ⟨rfl, rfl⟩
    | cons b l' => cases h
  | cons a l ih => cases l' with
    | nil => cases h
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨i1, i2⟩ := ih h3
      cases hb : q b with
      | true => rw [hb] at h1; simp [h1, hb, h2, i2]
      | false => rw [hb] at h1; simp [h1, hb, i1, i2]

theorem readSel_eq (J : JsOps V) (arr : List V → V) (m : Bool) (q : Opt V → Bool) (os : List (Opt V)) :
    readSel J arr m q os = if m then arr ((os.filter q).map (·.ov J)) else
      ((os.find? q).map (·.ov J)).getD (((os.find? (fun o => !o.disabled)).map (·.ov J)).getD J.null) := by
  unfold readSel; split
  · rfl
  · cases os.find? q with
    | some o => rfl
    | none => cases os.find? (fun o => !o.disabled) <;> rfl

/-- ReadSelection depends on the options only through what the query, the option values and the disabledness are. -/
theorem readSel_congr (J : JsOps V) (arr : List V → V) (m : Bool) (q : Opt V → Bool) {l l' : List (Opt V)}
    (h : l.map (fun o => (q o, o.ov J, o.disabled)) = l'.map (fun o => (q o, o.ov J, o.disabled))) :
    readSel J arr m q l = readSel J arr m q l' := by
  have h1 := find_congr q (·.ov J) (l := l) (l' := l') (by
    have := congrArg (List.map (fun x : Bool × V × Bool => (x.1, x.2.1))) h; simpa [Function.comp_def] using this)
  have h2 := find_congr (fun o => !o.disabled) (·.ov J) (l := l) (l' := l') (by
    have := congrArg (List.map (fun x : Bool × V × Bool => (!x.2.2, x.2.1))) h; simpa [Function.comp_def] using this)
  rw [readSel_eq, readSel_eq, h1.1, h1.2, h2.1]

/-- A choice in a single `select` selects the option at the first chosen position. -/
theorem pick_find (ks : List Nat) (os : List (Opt V)) :
    (pick false ks os).find? (·.sel) = ks.head?.bind (fun k => (pick false ks os)[k]?) := by
  have hs : ∀ j o', (pick false ks os)[j]? = some o' → o'.sel = (ks.head? == some j) := by
    intro j o' h
    unfold pick at h
    rw [List.getElem?_mapIdx] at h
    obtain ⟨o, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  cases hk : ks.head? with
  | none =>
    refine List.find?_eq_none.mpr (fun o ho => ?_)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ho
    rw [hs j o hj, hk]; simp
  | some k =>
    simp only [Option.bind_some]
    cases hg : (pick false ks os)[k]? with
    | none =>
      refine List.find?_eq_none.mpr (fun o ho => ?_)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ho
      rw [hs j o hj, hk]
      intro h; simp at h; subst h; rw [hg] at hj; cases hj
    | some o' =>
      obtain ⟨hlt, hk'⟩ := List.getElem?_eq_some_iff.mp hg
      refine List.find?_eq_some_iff_getElem.mpr ⟨by rw [hs k o' hg, hk]; simp, k, hlt, hk', fun j hj => ?_⟩
      rw [hs j _ (List.getElem?_eq_getElem (Nat.lt_trans hj hlt)), hk]
      have : k ≠ j := by omega
      simp [this]

theorem pick_ov (J : JsOps V) (m : Bool) (ks : List Nat) (os : List (Opt V)) (j : Nat) :
    ((pick m ks os)[j]?).map (fun o => (o.ov J, o.disabled)) = (os[j]?).map (fun o => (o.ov J, o.disabled)) := by
  have h := congrArg (fun l => l[j]?) (map_of_core (fun o => (o.ov J, o.disabled)) (fun _ => rfl) (pick_core m ks os))
  simpa using h

/-- What a choice in a single `select` makes the binding read: the option value of the chosen option, or, if nothing is selected, of
    the first option that is not disabled, or null (sec-bindselectvalue step 2). -/
theorem readSel_pick (J : JsOps V) (arr : List V → V) (ks : List Nat) (os : List (Opt V)) :
    let w := readSel J arr false (·.sel) (pick false ks os)
    (∀ k o, ks.head? = some k → os[k]? = some o → w = o.ov J) ∧
    ((∀ k, ks.head? = some k → os[k]? = none) →
      (∀ pre o post, os = pre ++ o :: post → o.disabled = false → (∀ x ∈ pre, x.disabled = true) → w = o.ov J) ∧
      ((∀ x ∈ os, x.disabled = true) → w = J.null)) := by
  intro w
  have hw : w = (((ks.head?.bind (fun k => (pick false ks os)[k]?)).map (·.ov J)).getD
      (((os.find? (fun o => !o.disabled)).map (·.ov J)).getD J.null)) := by
    show readSel _ _ _ _ _ = _
    rw [readSel_eq, pick_find]; simp only [Bool.false_eq_true, ite_false]
    rw [(find_congr (fun o => !o.disabled) (·.ov J) (map_of_core (fun o => (!o.disabled, o.ov J)) (fun _ => rfl) (pick_core false ks os))).1]
  constructor
  · intro k o hk ho
    have h := pick_ov J false ks os k
    rw [ho] at h
    cases hg : (pick false ks os)[k]? with
    | none => rw [hg] at h; cases h
    | some o' =>
      rw [hg] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [hw, hk]; simp only [Option.bind_some, hg, Option.map_some, Option.getD_some]; exact h.1
  · intro hn
    have h0 : ks.head?.bind (fun k => (pick false ks os)[k]?) = none := by
      cases hk : ks.head? with
      | none => rfl
      | some k =>
        have h := pick_ov J false ks os k
        rw [hn k hk] at h
        simpa using h
    rw [h0] at hw
    refine ⟨fun pre o post ho hd hp => ?_, fun hd => ?_⟩
    · have : os.find? (fun o => !o.disabled) = some o := by
        rw [ho, List.find?_append, List.find?_eq_none.mpr (fun x hx => by simp [hp x hx])]; simp [hd]
      rw [hw, this]; rfl
    · rw [hw, List.find?_eq_none.mpr (fun x hx => by simp [hd x hx])]; rfl

section
variable [DecidableEq V] {E : FEnv V} {i : Nat} {c : SelCtl V}

/-! ## The change event -/

/-- A choice with a `change` event assigns what ReadSelection gives (sec-bindselectvalue step 3). -/
theorem pick_step (hi : i < E.base.n) (hc : E.sel i = some c) {p : FPage V} (he : p.base.error = none) (ks : List Nat) :
    let q := step E p (.pick i ks true)
    let w := readSel E.base.J (E.newArr p.fresh) c.mult (·.sel) (pick c.mult ks (p.sels i).opts)
    q.base.sets = p.base.sets ++ [((E.base.ctl i).var, w)] ∧
      (q.base.vars (E.base.ctl i).var = w ∨ E.base.J.strictEq w (p.base.vars (E.base.ctl i).var) = true ∧
        q.base.vars (E.base.ctl i).var = p.base.vars (E.base.ctl i).var) := by
  intro q w
  have hq : q = changeSel E i c (·.sel) (setSel i { p.sels i with opts := pick c.mult ks (p.sels i).opts } p) := by
    show step E p _ = _
    unfold step; rw [ite_eq_right (by simp [he]), memo_eq]; dsimp only; rw [hc]; dsimp only; rw [ite_eq_left hi]; rfl
  have hw : readSel E.base.J (E.newArr p.fresh) c.mult (·.sel)
      ((setSel i { p.sels i with opts := pick c.mult ks (p.sels i).opts } p).sels i).opts = w := by
    show _ = readSel _ _ _ _ _; simp [setSel]
  have hb : q.base = setVar E.base (E.base.ctl i).var w p.base := by
    rw [hq, ← hw]; rfl
  rw [hb]
  exact ⟨Pkg11Bindings05.setVar_sets _ _ _ _, Pkg11Bindings05.setVar_vars' _ _ _ _⟩

/-- **bind.select.change-event**: in every page, a `change` event of a single `select` assigns one value: the option value of
    the option that is selected; if no option is selected, that of the first option that is not disabled; null if there is
    none. The bound variable then has that value, or one that is strictly equal to it. -/
theorem change_event (hi : i < E.base.n) (hc : E.sel i = some c) (hm : c.mult = false) {p : FPage V} (he : p.base.error = none)
    (ks : List Nat) :
    ∃ w, (step E p (.pick i ks true)).base.sets = p.base.sets ++ [((E.base.ctl i).var, w)] ∧
      Is E.base.J w ((step E p (.pick i ks true)).base.vars (E.base.ctl i).var) ∧
      (∀ k o, ks.head? = some k → (p.sels i).opts[k]? = some o → w = o.ov E.base.J) ∧
      ((∀ k, ks.head? = some k → (p.sels i).opts[k]? = none) →
        (∀ pre o post, (p.sels i).opts = pre ++ o :: post → o.disabled = false → (∀ x ∈ pre, x.disabled = true) →
          w = o.ov E.base.J) ∧
        ((∀ x ∈ (p.sels i).opts, x.disabled = true) → w = E.base.J.null)) := by
  obtain ⟨h1, h2⟩ := pick_step hi hc he ks
  obtain ⟨h3, h4⟩ := readSel_pick E.base.J (E.newArr p.fresh) ks (p.sels i).opts
  rw [hm] at h1 h2
  refine ⟨_, h1, ?_, h3, h4⟩
  rcases h2 with h2 | ⟨h2, h5⟩
  · exact .inl h2
  · exact .inr (by rw [h5]; exact h2)

/-! ## Pages that a run gives -/

/-- The page after a mount, the steps `l` and a tick. -/
def after (E : FEnv V) (σ : Store V) (els : Nat → El V) (l : List (Step V)) : FPage V := run E (mount E σ els) (l ++ [.tick])

theorem settled_after (L : Laws E) {σ : Store V} {els : Nat → El V} {l : List (Step V)} (he : (after E σ els l).base.error = none) :
    Settled E (after E σ els l) := settled_tick L σ els l he

/-- What the theorems on the selection of the `select` `i` suppose of the run: the objects that the bindings create are new
    (`NewLaws`; the program uses none of them), the option values change only through `value` attributes (`Steady`), and the
    steps are quiet for `i` (`QuietStep`). -/
structure Fair (E : FEnv V) (i : Nat) (c : SelCtl V) (σ : Store V) (els : Nat → El V) (l : List (Step V)) : Prop where
  new : NewLaws E
  steady : Steady E.base.J c
  vars : ∀ b, Older E 0 (σ b)
  files : ∀ j f, (els j).files = some f → Older E 0 f
  old : ∀ s ∈ l, OldStep E s
  quiet : ∀ s ∈ l, QuietStep E i c s

theorem after_sel (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V} {l : List (Step V)}
    (he : (after E σ els l).base.error = none) : SelInv E i c (after E σ els l) :=
  (reach_inv (qt := False) L (fun h => h.elim) (fun h => h.elim) hi hc (fun h => h.elim) (l ++ [Step.tick]) (fun h => h.elim)
    (fun h => h.elim) he).sel

theorem after_fair (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V} {l : List (Step V)}
    (F : Fair E i c σ els l) (he : (after E σ els l).base.error = none) : Inv E i c True (after E σ els l) := by
  refine reach_inv L (fun _ => F.new) (fun _ => F.steady) hi hc (fun _ => ⟨F.vars, F.files⟩) (l ++ [Step.tick]) (fun _ s hs => ?_)
    (fun _ s hs => ?_) he
  · rcases List.mem_append.mp hs with h | h
    · exact F.old s h
    · cases List.mem_singleton.mp h; trivial
  · rcases List.mem_append.mp hs with h | h
    · exact F.quiet s h
    · cases List.mem_singleton.mp h; trivial

omit [DecidableEq V] in
/-- The current value that the runtime remembers for a `select` is the bound value (sec-bindselectvalue). -/
theorem settled_current {p : FPage V} (hs : Settled E p) (hi : i < E.base.n) (h : SelInv E i c p) :
    ∃ w, (p.sels i).current = some w ∧ Is E.base.J w (p.base.vars (E.base.ctl i).var) := by
  rcases h.cur with h1 | h1
  · rw [hs.dirty i hi] at h1; cases h1
  · exact h1

omit [DecidableEq V] in
theorem settled_fits {p : FPage V} (hs : Settled E p) (h : SelInv E i c p) :
    FitsAll E.base.J (c.opts p.base.vars) (p.sels i).opts := by
  obtain ⟨σ, h1, h2⟩ := h.fit
  rw [h1 hs.stale]; exact h2

omit [DecidableEq V] in
/-- After a tick the options that match the current value are selected. -/
theorem settled_match {p : FPage V} (hs : Settled E p) (hi : i < E.base.n) (h : Inv E i c True p) :
    ∃ w, Is E.base.J w (p.base.vars (E.base.ctl i).var) ∧
      (Settable E.S c.mult w → (p.sels i).opts.map (·.sel) = wanted E.S c.mult w (p.sels i).opts) := by
  obtain ⟨w, h1, h2⟩ := settled_current hs hi h.sel
  refine ⟨w, h2, ?_⟩
  rcases (h.quiet trivial).matched with h3 | h3 | ⟨k, _, h3⟩ | ⟨w', h3, h4⟩
  · rw [hs.dirty i hi] at h3; cases h3
  · rw [hs.pend] at h3; cases h3
  · rw [hs.pend] at h3; cases h3
  · rw [h1] at h3; cases h3; exact h4

/-- **The selection follows the bound value**: after a mount, any steps (`Fair`) and a tick, the options that match the bound
    value are selected and no others (`wanted`, `wanted_single`; for `multiple` if it is an array). -/
theorem selection_match (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V}
    {l : List (Step V)} (F : Fair E i c σ els l) (he : (after E σ els l).base.error = none) :
    ∃ w, Is E.base.J w ((after E σ els l).base.vars (E.base.ctl i).var) ∧ (Settable E.S c.mult w →
      ((after E σ els l).sels i).opts.map (·.sel) = wanted E.S c.mult w ((after E σ els l).sels i).opts) :=
  settled_match (settled_after L he) hi (after_fair L hi hc F he)

/-! ## The option value -/

omit [DecidableEq V] in
theorem mem_none {t : OptT V} (hv : t.value = none) (hk : ∀ v, t.kids ≠ [.expr v]) : t.mem = none := by
  unfold OptT.mem
  split
  · rename_i v h; rw [hv] at h; cases h
  · rename_i h; exact absurd h (hk _)
  · rfl

/-- **bind.select.option-text-value**: let an option of the template have no `value` attribute and no single expression tag as
    content. After every run its element has as option value the `text` property of the option as a String (its text with
    ASCII whitespace stripped and collapsed), and when a user selects it in a single `select`, the binding assigns that
    String. -/
theorem option_text_value (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V} {l : List (Step V)}
    (he : (after E σ els l).base.error = none) {j : Nat} {k : V} {t : OptT V}
    (hj : (c.opts (after E σ els l).base.vars)[j]? = some (k, t)) (hv : t.value = none) (hk : ∀ v, t.kids ≠ [.expr v]) :
    ∃ o, ((after E σ els l).sels i).opts[j]? = some o ∧ o.ov E.base.J = E.base.J.str (stripCollapse (t.text E.base.J)) ∧
      (c.mult = false → (step E (after E σ els l) (.pick i [j] true)).base.sets =
        (after E σ els l).base.sets ++ [((E.base.ctl i).var, E.base.J.str (stripCollapse (t.text E.base.J)))]) := by
  obtain ⟨h1, h2⟩ := settled_fits (settled_after L he) (after_sel L hi hc he)
  have hlt : j < ((after E σ els l).sels i).opts.length := by
    rw [show ((after E σ els l).sels i).opts.length = _ from h1]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hf := h2 j _ _ hj (List.getElem?_eq_getElem hlt)
  obtain ⟨g1, g2⟩ := hf.none (mem_none hv hk)
  have hov : (((after E σ els l).sels i).opts[j]).ov E.base.J = E.base.J.str (stripCollapse (t.text E.base.J)) := by
    show Option.getD _ (E.base.J.str (Option.getD _ (stripCollapse _))) = _
    rw [g1, g2, hf.text]; rfl
  refine ⟨_, List.getElem?_eq_getElem hlt, hov, fun hm => ?_⟩
  obtain ⟨w, h3, _, h4, _⟩ := change_event hi hc hm he [j]
  rw [h3, h4 j _ rfl (List.getElem?_eq_getElem hlt), hov]

/-! ## Multiple selections -/

omit [DecidableEq V] in
theorem is_arr (L : Laws E) {w v : V} (h : Is E.base.J w v) : E.isArr w = E.isArr v := by
  rcases h with h | h
  · rw [h]
  · exact L.cong_arr _ _ h

omit [DecidableEq V] in
theorem is_nullish (L : Laws E) {w v : V} (h : Is E.base.J w v) : E.base.J.nullish w = E.base.J.nullish v := by
  rcases h with h | h
  · rw [h]
  · exact L.cong_nullish _ _ h

/-- **bind.select.multiple**, the selection: after a mount, any steps (`Fair`) and a tick, if the bound value of a `select` with
    `multiple` is an array, an option is selected exactly when the array includes its option value. -/
theorem multiple_match (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) (hm : c.mult = true) {σ : Store V} {els : Nat → El V}
    {l : List (Step V)} (F : Fair E i c σ els l) (he : (after E σ els l).base.error = none)
    (ha : E.isArr ((after E σ els l).base.vars (E.base.ctl i).var) = true) :
    ∀ o ∈ ((after E σ els l).sels i).opts,
      o.sel = E.base.J.includes ((after E σ els l).base.vars (E.base.ctl i).var) (o.ov E.base.J) := by
  obtain ⟨w, h1, h2⟩ := settled_match (settled_after L he) hi (after_fair L hi hc F he)
  have hw : E.isArr w = true := by rw [is_arr L h1]; exact ha
  have h3 := h2 (fun _ => ⟨hw, L.arr_nullish w hw⟩)
  unfold wanted at h3; rw [ite_eq_left hm] at h3
  have h4 := List.map_inj_left.mp h3
  intro o ho
  rw [h4 o ho]
  show E.base.J.includes w _ = _
  rcases h1 with h1 | h1
  · rw [h1]; rfl
  · exact L.cong_includes _ _ _ h1

/-- **bind.select.multiple**, the assignment: after a `change` event the bound variable is a new array, which is strictly
    equal to no value of the page, of the option values of the selected options in tree order. -/
theorem multiple_change (hi : i < E.base.n) (hc : E.sel i = some c) (hm : c.mult = true) (N : NewLaws E) {p : FPage V} (hb : BornP E p)
    (he : p.base.error = none) (ks : List Nat) :
    let a := E.newArr p.fresh (((p.sels i).opts.zipIdx.filter (fun x => ks.contains x.2)).map (fun x => x.1.ov E.base.J))
    (step E p (.pick i ks true)).base.sets = p.base.sets ++ [((E.base.ctl i).var, a)] ∧
      (step E p (.pick i ks true)).base.vars (E.base.ctl i).var = a ∧
      ∀ b, E.base.J.strictEq a (p.base.vars b) = false := by
  intro a
  obtain ⟨h1, h2⟩ := pick_step hi hc he ks
  have hw : readSel E.base.J (E.newArr p.fresh) c.mult (·.sel) (pick c.mult ks (p.sels i).opts) = a := by
    rw [hm]; unfold readSel; rw [ite_eq_left rfl, pick_filter]
  rw [hw] at h1 h2
  refine ⟨h1, ?_, fun b => new_ne N (hb.vars b) _⟩
  rcases h2 with h2 | ⟨h2, _⟩
  · exact h2
  · rw [new_ne N (hb.vars _)] at h2; cases h2

/-- The hypothesis `BornP` of `multiple_change` holds in every page of a run. -/
theorem after_born (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V} {l : List (Step V)}
    (F : Fair E i c σ els l) (he : (after E σ els l).base.error = none) : BornP E (after E σ els l) :=
  (after_fair L hi hc F he).born trivial

/-! ## Invalid values -/

omit [DecidableEq V] in
/-- The warning of a run of the effect, and the selection, for the value of a variable. -/
theorem warns_add {W ws : List Nat} {i j : Nat} {b : Bool} {P : Prop} (hj : i ≠ j) (h : i ∈ ws ↔ P) :
    ∃ ws', (if b then (W ++ ws) ++ [j] else W ++ ws) = W ++ ws' ∧ (i ∈ ws' ↔ P) := by
  cases b with
  | true => exact ⟨ws ++ [j], by simp, by simp [hj, h]⟩
  | false => exact ⟨ws, by simp, h⟩

omit [DecidableEq V] in
theorem warns_self {W ws : List Nat} {i : Nat} {b : Bool} {P : Prop} (hb : b = true ↔ P) (h : i ∈ ws → P) :
    ∃ ws', (if b then (W ++ ws) ++ [i] else W ++ ws) = W ++ ws' ∧ (i ∈ ws' ↔ P) := by
  cases b with
  | true => exact ⟨ws ++ [i], by simp, by simp [hb.mp rfl]⟩
  | false => exact ⟨ws, by simp, h, fun hp => by have := hb.mpr hp; cases this⟩

/-- The step of the proof of `multiple_invalid`: the warnings of the select `i` for the value `v` since the page `p`. -/
def Warned (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) (v : V) (q : FPage V) : Prop :=
  ∃ ws, q.warns = p.warns ++ ws ∧
    ((q.base.dirty i = true ∧ i ∉ ws) ∨ (q.sels i).current = some v ∧ (i ∈ ws ↔ Invalid E.S c.mult v))

/-- **bind.select.multiple-invalid**: let the program assign `v` to the bound variable of a `select` with `multiple`, in
    development or production mode (`E.base.dev` is any). By the next tick the runtime emits the warning
    `select_multiple_invalid_value` for that `select` exactly if `v` is neither undefined, null nor an array; and then, if the
    assignment does not change its options, its selection is unchanged. The bound value stays `v`. -/
theorem multiple_invalid (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V}
    {els : Nat → El V} {l : List (Step V)} (he : (after E σ els l).base.error = none) (v : V)
    (hv : E.base.J.strictEq v ((after E σ els l).base.vars (E.base.ctl i).var) = false)
    (hq : (run E (after E σ els l) [.assign (E.base.ctl i).var v, .tick]).base.error = none) :
    let p := after E σ els l
    let q := run E p [.assign (E.base.ctl i).var v, .tick]
    q.base.vars (E.base.ctl i).var = v ∧
    (∃ ws, q.warns = p.warns ++ ws ∧ (i ∈ ws ↔ Invalid E.S c.mult v)) ∧
    (Invalid E.S c.mult v → touched E.base.J (p.sels i).opts (c.opts (upd p.base.vars (E.base.ctl i).var v)) = false →
      (q.sels i).opts.map (·.sel) = (p.sels i).opts.map (·.sel)) := by
  intro p q
  have hS : Settled E p := settled_after L he
  -- the page after the assignment
  have h1 : step E p (.assign (E.base.ctl i).var v) = assign E (E.base.ctl i).var v p := by
    unfold step; rw [ite_eq_right (by simp [hS.error]), memo_eq]
  have hA : Assigned E p (assign E (E.base.ctl i).var v p) := .assign E _ v p
  generalize hp1 : assign E (E.base.ctl i).var v p = p1 at h1 hA
  have hsv : p1.base.vars = upd p.base.vars (E.base.ctl i).var v ∧ p1.base.stale = true ∧ p1.base.dirty i = true := by
    have : p1.base = { setVar E.base (E.base.ctl i).var v p.base with sets := p.base.sets } := by rw [← hp1]; rfl
    rw [this]; unfold setVar; rw [ite_eq_right (by rw [hv]; simp)]
    exact ⟨rfl, rfl, by simp [hi]⟩
  obtain ⟨hv1, hst, hd⟩ := hsv
  have he1 : p1.base.error = none := hA.error.trans hS.error
  have hm1 : Mounted E p1 := hA.mounted hS.mounted
  have hq2 : q = step E p1 .tick := by show step E (step E p _) .tick = _; rw [h1]
  have hq3 := hq
  rw [show run E (after E σ els l) [.assign (E.base.ctl i).var v, .tick] = q from rfl, hq2] at hq3
  obtain ⟨h2, _⟩ := step_tick E p1 hq3
  rw [h2] at hq2 hq3
  obtain ⟨t1, _, _, _⟩ := tick_quiet L hm1 (hA.obs hS.pend) hq3
  obtain ⟨_, t2, t3⟩ := tick_parts E p1 hq3
  rw [drain_nil E p1 (hA.pend.trans hS.pend)] at t2 t3
  have hvb : p1.base.vars (E.base.ctl i).var = v := by rw [hv1]; simp
  -- the flush
  have hf := flush_from L he1 hst hm1 (fun r => Warned E i c p v r ∧ (Invalid E.S c.mult v →
      touched E.base.J (p.sels i).opts (c.opts p1.base.vars) = false →
      (r.sels i).opts.map (·.sel) = (p.sels i).opts.map (·.sel) ∧ .observe i ∉ r.pend))
    ⟨⟨[], by show p1.warns = _; rw [hA.warns]; simp, .inl ⟨hd, by simp⟩⟩, fun _ ht => by
      rw [updateAll_sel hi hc, hA.sels]
      refine ⟨updateSel_sel E.S _ c _ (L.keyed i c hc) (touched_moved ht), fun hin => ?_⟩
      rcases (updateAll_pend E p1 _).mp hin with h | ⟨j, cj, _, hcj, htj, h⟩
      · rw [hA.pend, hS.pend] at h; cases h
      · cases h; rw [hc] at hcj; cases hcj; rw [hA.sels, ht] at htj; cases htj⟩
    (fun j r hj ⟨⟨ws, g1, g2⟩, g3⟩ => by
      obtain ⟨_, e1, _, _⟩ := Pkg11Bindings05.effect_vars_kind E.base false j { r.base with dirty := upd r.base.dirty j false } (L.noContent j)
      have hij : i ≠ j := fun h => by subst h; rw [hc] at hj; cases hj
      refine ⟨⟨ws, g1, g2.imp (fun h => ⟨?_, h.2⟩) id⟩, g3⟩
      show (Pkg11Bindings05.effectBody _ _ _ _).dirty i = _; rw [e1]; simp [hij, h.1])
    (fun j cj r w hj hw hrv ⟨⟨ws, g1, g2⟩, g3⟩ => by
      rw [selEffect_again E j cj r hw]
      by_cases hij : i = j
      · subst hij; rw [hc] at hj; cases hj
        have hval : r.base.vars (E.base.ctl i).var = v := by rw [hrv]; exact hvb
        rw [hval]
        obtain ⟨s1, s2⟩ := selectOptions_warns E.S c.mult v false (r.sels i).opts
        refine ⟨?_, fun h1 h2 => ⟨by simp only [Pkg11Bindings05.upd_same]; rw [s2 h1]; exact (g3 h1 h2).1, (g3 h1 h2).2⟩⟩
        obtain ⟨ws', k1, k2⟩ := warns_self (W := p.warns) (ws := ws) s1 (fun h => by
          rcases g2 with g2 | g2
          · exact absurd h g2.2
          · exact g2.2.mp h)
        exact ⟨ws', by show (if _ then r.warns ++ [i] else r.warns) = _; rw [g1]; exact k1, .inr ⟨by simp, k2⟩⟩
      · refine ⟨?_, fun h1 h2 => by simp only [Pkg11Bindings05.upd_other _ _ _ _ hij]; exact g3 h1 h2⟩
        rcases g2 with g2 | g2
        · obtain ⟨ws', k1, k2⟩ := warns_add (W := p.warns) (b := (selectOptions E.S cj.mult (r.base.vars (E.base.ctl j).var) false
            (r.sels j).opts).2) hij (iff_false_intro g2.2)
          exact ⟨ws', by show (if _ then r.warns ++ [j] else r.warns) = _; rw [g1]; exact k1,
            .inl ⟨by show upd _ _ _ i = _; simp [hij, g2.1], fun h => k2.mp h⟩⟩
        · obtain ⟨ws', k1, k2⟩ := warns_add (W := p.warns) (b := (selectOptions E.S cj.mult (r.base.vars (E.base.ctl j).var) false
            (r.sels j).opts).2) hij g2.2
          exact ⟨ws', by show (if _ then r.warns ++ [j] else r.warns) = _; rw [g1]; exact k1, .inr ⟨by simp [hij, g2.1], k2⟩⟩)
    (fun _ _ h => h)
  obtain ⟨⟨ws, g1, g2⟩, g3⟩ := hf
  have g4 : ((flush E p1).sels i).current = some v ∧ (i ∈ ws ↔ Invalid E.S c.mult v) := by
    rcases g2 with g2 | g2
    · rw [(flush_done E p1 t2).2 i hi] at g2; cases g2.1
    · exact g2
  -- the microtasks
  have hdr := drain_inv E (fun r => ObsOnly r ∧ (r.sels i).current = some v ∧
      (∃ ws, r.warns = p.warns ++ ws ∧ (i ∈ ws ↔ Invalid E.S c.mult v)) ∧ (Invalid E.S c.mult v →
        touched E.base.J (p.sels i).opts (c.opts p1.base.vars) = false →
        (r.sels i).opts.map (·.sel) = (p.sels i).opts.map (·.sel) ∧ .observe i ∉ r.pend))
    (fun r m rest ⟨k1, k2, ⟨ws, k3, k4⟩, k5⟩ => by
      cases m with
      | handlers k => exact absurd List.mem_cons_self (k1 k)
      | observe j =>
        have k6 : ObsOnly (withPend rest r) := fun k hk => k1 k (List.mem_cons_of_mem _ hk)
        cases hj : E.sel j with
        | none =>
          have : runPend E r (.observe j) = r := by unfold runPend; dsimp only; rw [hj]
          rw [this]
          exact ⟨k6, k2, ⟨ws, k3, k4⟩, fun h1 h2 => ⟨(k5 h1 h2).1, fun h => (k5 h1 h2).2 (List.mem_cons_of_mem _ h)⟩⟩
        | some cj =>
          have : runPend E r (.observe j) = observe E j cj r := by unfold runPend; dsimp only; rw [hj]
          rw [this]
          by_cases hij : i = j
          · subst hij; rw [hc] at hj; cases hj
            refine ⟨k6, (observe_self E i c r).1.trans k2, ?_, fun h1 h2 => absurd List.mem_cons_self (k5 h1 h2).2⟩
            have hw : (withPend rest (observe E i c r)).warns =
                if (selectOptions E.S c.mult v false (withDefault E c (r.sels i))).2 then r.warns ++ [i] else r.warns := by
              show (observe E i c r).warns = _
              unfold observe; dsimp only; rw [show (r.sels i).current = some v from k2]
            obtain ⟨ws', e1, e2⟩ := warns_self (W := p.warns) (ws := ws)
              (selectOptions_warns E.S c.mult v false (withDefault E c (r.sels i))).1 k4.mp
            exact ⟨ws', by rw [hw, show r.warns = _ from k3]; exact e1, e2⟩
          · have hk := Keep.observe E hij cj r
            refine ⟨k6, by show ((observe E j cj r).sels i).current = _; rw [hk.sels]; exact k2, ?_, fun h1 h2 =>
              ⟨by show ((observe E j cj r).sels i).opts.map _ = _; rw [hk.sels]; exact (k5 h1 h2).1,
                fun h => (k5 h1 h2).2 (List.mem_cons_of_mem _ h)⟩⟩
            show ∃ ws, (observe E j cj r).warns = _ ∧ _
            unfold observe; dsimp only
            split
            · rw [show r.warns = _ from k3]; exact warns_add hij k4
            · exact ⟨ws, k3, k4⟩)
    (flush E p1) ⟨flush_obs E (hA.obs hS.pend), g4.1, ⟨ws, g1, g4.2⟩, g3⟩
  rw [hq2]
  refine ⟨by rw [t1]; exact hvb, ?_, fun h1 h2 => ?_⟩
  · rw [t3]; exact hdr.2.2.1
  · rw [t3]; exact (hdr.2.2.2 h1 (by rw [hv1]; exact h2)).1

/-- **bind.select.multiple-invalid** at the mount, in development or production mode: if the bound value of a `select` with
    `multiple` is then neither undefined, null nor an array, the runtime has emitted the warning for it. (SelectOptions leaves
    the selection unchanged: `selectOptions_warns`.) -/
theorem multiple_invalid_mount (L : Laws E) (N : NewLaws E) (hi : i < E.base.n) (hc : E.sel i = some c) (σ : Store V) (els : Nat → El V)
    (he : (mount E σ els).base.error = none) (h : Invalid E.S c.mult ((mount E σ els).base.vars (E.base.ctl i).var)) :
    i ∈ (mount E σ els).warns := by
  obtain ⟨h1, h2⟩ := mount_setups E σ els he
  have hs := (inv_setups (qt := False) L (fun h => h.elim) hi hc (σ := σ) (els := els) (fun h => h.elim) h2).2
  have hinv := (reach_inv (qt := False) L (fun h => h.elim) (fun h => h.elim) hi hc (fun h => h.elim) (σ := σ) (els := els) []
    (fun h => h.elim) (fun h => h.elim) he).sel.cur
  have key : (mount E σ els).base.dirty i = true ∨ ∀ w, ((mount E σ els).sels i).current = some w → Invalid E.S c.mult w →
      i ∈ (mount E σ els).warns := by
    rw [h1]
    refine flushLoop_inv E (fun q => q.base.dirty i = true ∨ ∀ w, (q.sels i).current = some w → Invalid E.S c.mult w → i ∈ q.warns)
      (fun q _ _ g => g.imp id (fun g w hw => ?_)) (fun j q _ _ _ hj g => ?_) (fun j cj q _ _ _ hj _ g => ?_) (fun _ _ g => g) _ _ (.inl hs)
    · rw [updateAll_sel hi hc, (updateSel_cases E.S _ c _).1] at hw; exact g w hw
    · have hij : i ≠ j := fun h => by subst h; rw [hc] at hj; cases hj
      obtain ⟨_, e1, _, _⟩ := Pkg11Bindings05.effect_vars_kind E.base false j { q.base with dirty := upd q.base.dirty j false } (L.noContent j)
      refine g.imp (fun g => ?_) id
      show (Pkg11Bindings05.effectBody _ _ _ _).dirty i = _; rw [e1]; simp [hij, g]
    · by_cases hij : i = j
      · subst hij; rw [hc] at hj; cases hj
        right; intro w hw hinv
        unfold selEffect at hw ⊢; dsimp only at hw ⊢
        split at hw
        · have hw : (upd (upd q.sels i _) i _ i).current = some w := hw
          rw [Pkg11Bindings05.upd_same] at hw
          cases hw
          have : E.isArr (readSel E.base.J (E.newArr q.fresh) c.mult (·.sel) (selectOptions E.S c.mult (q.base.vars (E.base.ctl i).var)
              (q.sels i).current.isNone (q.sels i).opts).1) = true := by unfold readSel; rw [ite_eq_left hinv.1]; exact N.isArr _ _
          exact absurd (hinv.2.2.symm.trans this) (by simp)
        · rename_i hcond
          rw [ite_eq_right hcond]
          have hw : (upd q.sels i _ i).current = some w := hw
          rw [Pkg11Bindings05.upd_same] at hw
          cases hw
          show i ∈ if _ then _ else _
          rw [ite_eq_left ((selectOptions_warns E.S c.mult _ _ _).1.mpr hinv)]; simp
      · have hk := Keep.selEffect E hi hij cj q
        cases hd : (selEffect E j cj q).base.dirty i with
        | true => exact .inl rfl
        | false =>
          right; intro w hw hinv
          rcases g with g | g
          · rw [(hk.base.dirty hd).1] at g; cases g
          · rw [hk.sels] at hw
            have hin := g w hw hinv
            unfold selEffect; dsimp only
            split <;> (show i ∈ if _ then _ else _) <;> split <;> simp [hin]
  have hd : (mount E σ els).base.dirty i = false := by rw [h1] at he ⊢; exact (flush_done E _ he).2 i hi
  rcases key with k | k
  · rw [hd] at k; cases k
  rcases hinv with g | ⟨w, g1, g2⟩
  · rw [show (run E (mount E σ els) []).base.dirty i = false from hd] at g; cases g
  · refine k w g1 ⟨h.1, ?_, ?_⟩
    · exact (is_nullish L g2).trans h.2.1
    · exact (is_arr L g2).trans h.2.2

/-! ## Changed options -/

/-- **bind.select.options-change**: let the program assign variables after any run, so that a variable changes and the options
    of the `select` `i` change (an option is inserted, removed or moved, or the `value` attribute of one changes: `touched`).
    By the next tick the `select` has the options of the new state, and the options that match its current value are selected
    again (`wanted`, `wanted_single`; for `multiple` if it is an array); the bindings have assigned nothing, and the variables
    have the values that the program gave them. -/
theorem options_change (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V} {l : List (Step V)}
    (he : (after E σ els l).base.error = none) (as : List (Nat × V))
    (hv : (run E (after E σ els l) (assigns as)).base.vars ≠ (after E σ els l).base.vars)
    (ht : touched E.base.J ((after E σ els l).sels i).opts (c.opts (run E (after E σ els l) (assigns as)).base.vars) = true)
    (hq : (run E (after E σ els l) (assigns as ++ [.tick])).base.error = none) :
    let p := after E σ els l
    let q := run E p (assigns as ++ [.tick])
    q.base.vars = (run E p (assigns as)).base.vars ∧ q.base.sets = p.base.sets ∧
    FitsAll E.base.J (c.opts q.base.vars) (q.sels i).opts ∧
    ∃ w, Is E.base.J w (q.base.vars (E.base.ctl i).var) ∧
      (Settable E.S c.mult w → (q.sels i).opts.map (·.sel) = wanted E.S c.mult w (q.sels i).opts) := by
  intro p q
  have hS : Settled E p := settled_after L he
  have hA := Assigned.run E as p
  generalize hp1 : run E p (assigns as) = p1 at hA
  rw [show run E (after E σ els l) (assigns as) = p1 from hp1] at hv ht
  have hq2 : q = step E p1 .tick := by show run E p _ = _; rw [run_append, hp1]; rfl
  have hq3 : (step E p1 .tick).base.error = none := by rw [← hq2]; exact hq
  obtain ⟨h2, he1⟩ := step_tick E p1 hq3
  rw [h2] at hq2 hq3
  have hm1 : Mounted E p1 := hA.mounted hS.mounted
  obtain ⟨t1, t4, _, t5⟩ := tick_quiet L hm1 (hA.obs hS.pend) hq3
  obtain ⟨_, t2, t3⟩ := tick_parts E p1 hq3
  rw [drain_nil E p1 (hA.pend.trans hS.pend)] at t2 t3
  have hst : p1.base.stale = true := by
    cases h : p1.base.stale with
    | true => rfl
    | false => exact absurd (hA.stale h).2 hv
  -- the page `q` is itself a page of a run
  have hrun : q = run E (mount E σ els) ((l ++ [.tick]) ++ assigns as ++ [.tick]) := by
    rw [List.append_assoc, run_append]; rfl
  have hinv : SelInv E i c q := by
    rw [hrun]
    exact (reach_inv (qt := False) L (fun h => h.elim) (fun h => h.elim) hi hc (fun h => h.elim) _ (fun h => h.elim)
      (fun h => h.elim) (by rw [← hrun]; exact hq)).sel
  have hSq : Settled E q := by rw [hq2]; exact t5
  refine ⟨by rw [hq2]; exact t1, by rw [hq2, t4]; exact hA.sets, settled_fits hSq hinv, ?_⟩
  obtain ⟨w, w1, w2⟩ := settled_current hSq hi hinv
  refine ⟨w, w2, ?_⟩
  have hf : .observe i ∈ (flush E p1).pend := flush_from L he1 hst hm1 (fun r => .observe i ∈ r.pend)
    ((updateAll_pend E p1 _).mpr (.inr ⟨i, c, hi, hc, by rw [hA.sels]; exact ht, rfl⟩)) (fun _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => by rw [selEffect_pend]; exact h) (fun _ _ h => h)
  have hd := drain_inv E (fun r => ObsOnly r ∧ (.observe i ∈ r.pend ∨ ∀ w, (r.sels i).current = some w →
      Settable E.S c.mult w → (r.sels i).opts.map (·.sel) = wanted E.S c.mult w (r.sels i).opts))
    (fun r m rest ⟨k1, k2⟩ => by
      cases m with
      | handlers k => exact absurd List.mem_cons_self (k1 k)
      | observe j =>
        have k6 : ObsOnly (withPend rest r) := fun k hk => k1 k (List.mem_cons_of_mem _ hk)
        by_cases hij : i = j
        · subst hij
          have : runPend E r (.observe i) = observe E i c r := by unfold runPend; dsimp only; rw [hc]
          rw [this]
          obtain ⟨e1, _, _, _, e5⟩ := observe_self E i c r
          exact ⟨k6, .inr (fun w hw => e5 w (e1.symm.trans hw))⟩
        · have hk : (runPend E r (.observe j)).sels i = r.sels i := by
            unfold runPend; dsimp only; split
            · exact (Keep.observe E hij _ r).sels
            · rfl
          refine ⟨fun k hk => k6 k hk, k2.imp (fun h => ?_) (fun h => ?_)⟩
          · rcases List.mem_cons.mp h with h | h
            · cases h; exact absurd rfl hij
            · exact h
          · show ∀ w, ((runPend E r (.observe j)).sels i).current = some w → _ →
              ((runPend E r (.observe j)).sels i).opts.map _ = wanted _ _ _ ((runPend E r (.observe j)).sels i).opts
            rw [hk]; exact h)
    (flush E p1) ⟨flush_obs E (hA.obs hS.pend), .inl hf⟩
  rcases hd.2 with h | h
  · rw [drain_pend E _ t2] at h; cases h
  · rw [hq2, t3] at w1 ⊢; exact h w w1

end

end SvelteRender.Pkg11Bindings06
