/-
  Annex D.6 (SvelteRender), work package 02-markup-14: the `defaultValue` attribute of a `select` without `bind:value`
  (html.select.default-value).

  * `default_marks`: after every run and a tick exactly the options that match the default value have the `selected` attribute.
  * `default_initial`: the initial selection follows the default value.
  * `default_change`: a change of the default value updates the attributes and keeps the selection; `default_reset`: a form reset
    selects the default value.
  * `default_inserted`, `default_inserted_multiple`: a new option that matches is selected; `default_not_inserted`: without one the
    selection is the one that the host gives.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-02-14.
-/
import SvelteRender.Pkg02Markup14Rules

namespace SvelteRender.Pkg02Markup14

open SvelteRender.Pkg11Bindings05 (JsOps Store)
open SvelteRender.Pkg11Bindings06

variable {V : Type}

/-- Exactly the options that match the default value `d` have the `selected` attribute. -/
def MarksEq (S : SelOps V) (m : Bool) (d : V) (os : List (Opt V)) : Prop := os.map (·.dflt) = os.map (dfltMatch S m d)

theorem dfltMatch_ov (S : SelOps V) (m : Bool) (d : V) {l l' : List (Opt V)} (h : l.map (·.ov S.J) = l'.map (·.ov S.J)) :
    l.map (dfltMatch S m d) = l'.map (dfltMatch S m d) := by
  have : ∀ l : List (Opt V), l.map (dfltMatch S m d) =
      (l.map (·.ov S.J)).map (fun x => if m then !S.J.nullish d && S.J.includes d x else S.J.same x d) := by
    intro l; rw [List.map_map]; rfl
  rw [this l, this l', h]

theorem MarksEq.core {S : SelOps V} {m : Bool} {d : V} {l l' : List (Opt V)} (h : MarksEq S m d l) (hc : l'.map Opt.core = l.map Opt.core) :
    MarksEq S m d l' := by
  unfold MarksEq at *
  rw [map_of_core (·.dflt) (fun _ => rfl) hc, map_of_core (dfltMatch S m d) (fun _ => rfl) hc]; exact h

theorem applyDefault_marks (S : SelOps V) (m s pr : Bool) (d : V) (os : List (Opt V)) (hv : dfltValid S m d = true) :
    MarksEq S m d (applyDefault S m s pr d os) := List.map_congr_left (applyDefault_dflt S m s pr d os hv)

/-! ## A default value that changes nothing, and one that marks new options -/

theorem setSelAttr_same (m s : Bool) (k : Nat) (on : Bool) (os : List (Opt V)) (h : ∀ o, os[k]? = some o → o.dflt = on) :
    setSelAttr m s k on os = os := by
  unfold setSelAttr; split
  · rfl
  · rename_i o ho; rw [ite_eq_left (by simp [h o ho])]

/-- Where the `selected` attributes are those of the default value, it changes nothing. -/
theorem applyDefault_id (S : SelOps V) (m s : Bool) (d : V) (os : List (Opt V)) (h : MarksEq S m d os) :
    applyDefault S m s false d os = os := by
  unfold applyDefault; split
  · rfl
  · dsimp only
    rw [ite_eq_right (by simp)]
    have key : ∀ k, markLoop S m s d os k = os := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        unfold markLoop; dsimp only; rw [ih]
        cases ho : os[k]? with
        | none => rfl
        | some o =>
          refine setSelAttr_same _ _ _ _ _ (fun o' ho' => ?_)
          rw [ho] at ho'; cases ho'
          have := congrArg (fun l => l[k]?) h
          simp only [List.getElem?_map, ho, Option.map_some] at this
          exact Option.some.inj this
    exact key _

theorem keepLast_single {os : List (Opt V)} {j : Nat} (h : ∀ i o, os[i]? = some o → (o.sel = true ↔ i = j)) : keepLast os = os := by
  induction os generalizing j with
  | nil => rfl
  | cons a os ih =>
    unfold keepLast
    cases j with
    | zero =>
      have h1 : os.any (·.sel) = false := by
        rw [List.any_eq_false]; intro o ho hs
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
        have := (h (i + 1) os[i] (by simp)).mp hs; omega
      rw [ite_eq_right (by simp [h1])]
      congr 1
      have : ∀ os : List (Opt V), os.any (·.sel) = false → keepLast os = os := by
        intro os; induction os with
        | nil => intro _; rfl
        | cons b os ih =>
          intro hb; rw [List.any_cons, Bool.or_eq_false_iff] at hb
          unfold keepLast; rw [ite_eq_right (by simp [hb.2]), ih hb.2]
      exact this os h1
    | succ j =>
      have h1 : a.sel = false := by
        cases hs : a.sel with
        | false => rfl
        | true => have := (h 0 a rfl).mp hs; omega
      rw [ih (j := j) (fun i o ho => by have := h (i + 1) o (by simpa using ho); rw [this]; omega)]
      split
      · congr 1; cases a; cases h1; rfl
      · rfl

/-- **A default value selects the options that it marks newly** (html.select.default-value, HTML), in a `select` without `multiple`:
    if an option matches `d` that does not have the `selected` attribute yet and is not dirty, then after the default value is
    applied exactly one option is selected: the last such option, whatever was selected before. -/
theorem applyDefault_new (S : SelOps V) (s : Bool) (d : V) (os : List (Opt V)) {j : Nat} {o : Opt V} (hj : os[j]? = some o)
    (hd : o.dflt = false) (hi : o.dirty = false) (hm : dfltMatch S false d o = true)
    (hl : ∀ i o', j < i → os[i]? = some o' → ¬ (o'.dflt = false ∧ o'.dirty = false ∧ dfltMatch S false d o' = true)) :
    ∀ (i : Nat) x, (applyDefault S false s false d os)[i]? = some x → (x.sel = true ↔ i = j) := by
  have hdirty : ∀ k (on : Bool) (l : List (Opt V)), (setSelAttr false s k on l).map (·.dirty) = l.map (·.dirty) := by
    intro k on l
    unfold setSelAttr; split
    · rfl
    · rename_i x hx
      have hset : ∀ (l' : List (Opt V)) (y : Opt V), l'.map (·.dirty) = l.map (·.dirty) → y.dirty = x.dirty →
          (l'.set k y).map (·.dirty) = l.map (·.dirty) := by
        intro l' y h1 h2
        rw [List.map_set, h1, h2]
        apply List.ext_getElem?
        intro i
        by_cases hik : i = k
        · subst hik
          have hlt := (List.getElem?_eq_some_iff.mp hx).1
          rw [List.getElem?_set_self (by simpa using hlt), List.getElem?_map, hx]; rfl
        · rw [List.getElem?_set_ne (Ne.symm hik)]
      split
      · rfl
      · split
        · exact hset l _ rfl rfl
        · rw [askReset_dirty]
          split
          · exact hset _ _ (by rw [List.map_map]; rfl) rfl
          · exact hset _ _ rfl rfl
  have hjl : j < os.length := (List.getElem?_eq_some_iff.mp hj).1
  have key : ∀ k, k ≤ os.length → (markLoop S false s d os k).map (·.dirty) = os.map (·.dirty) ∧
      (j < k → ∀ (i : Nat) x, (markLoop S false s d os k)[i]? = some x → (x.sel = true ↔ i = j)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      have hkl : k < os.length := hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hc := markLoop_core S false s d os k (by omega) k
      rw [List.getElem?_eq_getElem hkl] at hc
      simp only [Option.map_some, Nat.lt_irrefl, ite_false] at hc
      unfold markLoop
      simp only [List.getElem?_eq_getElem hkl]
      refine ⟨(hdirty _ _ _).trans h1, fun hjk => ?_⟩
      cases hx : (markLoop S false s d os k)[k]? with
      | none => rw [hx] at hc; cases hc
      | some x =>
        rw [hx] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        have hxd : x.dflt = os[k].dflt := dflt_of_core hc
        have hxi : x.dirty = os[k].dirty := by
          have := congrArg (fun l => l[k]?) h1
          simpa [hx, List.getElem?_eq_getElem hkl] using this
        have hlen : k < (markLoop S false s d os k).length := (List.getElem?_eq_some_iff.mp hx).1
        by_cases hkj : k = j
        · -- the option itself
          subst hkj
          have ho : os[k] = o := by rw [List.getElem?_eq_getElem hkl] at hj; exact Option.some.inj hj
          rw [ho] at hxd hxi ⊢
          have h3 : ∀ (i : Nat) y, (((markLoop S false s d os k).map Opt.off).set k { x with dflt := true, sel := true })[i]? = some y →
              (y.sel = true ↔ i = k) := by
            intro i y hy
            by_cases hik : i = k
            · subst hik; rw [List.getElem?_set_self (by simpa using hlen)] at hy; cases hy; simp
            · rw [List.getElem?_set_ne (Ne.symm hik), List.getElem?_map] at hy
              obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp hy
              simp [Opt.off, hik]
          have h4 : setSelAttr false s k (dfltMatch S false d o) (markLoop S false s d os k) =
              ((markLoop S false s d os k).map Opt.off).set k { x with dflt := true, sel := true } := by
            unfold setSelAttr; rw [hx, hm]; dsimp only
            rw [ite_eq_right (by simp [hxd, hd]), ite_eq_right (by simp [hxi, hi])]
            unfold askReset
            simp only [Bool.not_false, Bool.and_self, ite_true, Bool.false_eq_true, ite_false]
            rw [ite_eq_left (List.any_eq_true.mpr ⟨_, List.mem_set (by simpa using hlen) _, rfl⟩)]
            exact keepLast_single h3
          rw [h4]; exact h3
        · -- an option after it
          have hlt : j < k := by omega
          have h3 := h2 hlt
          have hnew := hl k _ hlt (List.getElem?_eq_getElem hkl)
          unfold setSelAttr; rw [hx]; dsimp only
          split
          · exact h3
          · rename_i hne
            split
            · intro i y hy
              by_cases hik : i = k
              · subst hik; rw [List.getElem?_set_self hlen] at hy; cases hy; exact h3 i x hx
              · rw [List.getElem?_set_ne (Ne.symm hik)] at hy; exact h3 i y hy
            · rename_i hdi
              have hon : dfltMatch S false d os[k] = false := by
                cases hq : dfltMatch S false d os[k] with
                | false => rfl
                | true =>
                  exfalso; apply hnew
                  refine ⟨?_, ?_, hq⟩
                  · rw [← hxd]; rw [hq] at hne; simpa using hne
                  · rw [← hxi]; simpa using hdi
              rw [hon]
              simp only [Bool.false_and, Bool.false_eq_true, ite_false]
              have h5 : ∀ (i : Nat) y, ((markLoop S false s d os k).set k { x with dflt := false, sel := false })[i]? = some y →
                  (y.sel = true ↔ i = j) := by
                intro i y hy
                by_cases hik : i = k
                · subst hik; rw [List.getElem?_set_self hlen] at hy; cases hy; simp [hkj]
                · rw [List.getElem?_set_ne (Ne.symm hik)] at hy; exact h3 i y hy
              have hjs : ∃ y, ((markLoop S false s d os k).set k { x with dflt := false, sel := false })[j]? = some y := by
                have : j < ((markLoop S false s d os k).set k { x with dflt := false, sel := false }).length := by
                  rw [List.length_set]; omega
                exact ⟨_, List.getElem?_eq_getElem this⟩
              obtain ⟨y, hy⟩ := hjs
              unfold askReset
              rw [ite_eq_right (by simp), ite_eq_left (List.any_eq_true.mpr ⟨y, List.mem_of_getElem? hy, (h5 j y hy).mpr rfl⟩),
                keepLast_single h5]
              exact h5
  have he : applyDefault S false s false d os = markLoop S false s d os os.length := by unfold applyDefault dfltValid; simp
  rw [he]
  exact (key _ (Nat.le_refl _)).2 hjl

/-- With `multiple`, the default value selects each option that it marks newly and that is not dirty, and changes the selectedness of
    no other option whose `selected` attribute stays. -/
theorem applyDefault_new_multiple (S : SelOps V) (s : Bool) (d : V) (os : List (Opt V)) (hv : dfltValid S true d = true) {j : Nat}
    {o : Opt V} (hj : os[j]? = some o) :
    ∃ x, (applyDefault S true s false d os)[j]? = some x ∧
      x.sel = (if o.dflt = dfltMatch S true d o ∨ o.dirty = true then o.sel else dfltMatch S true d o) := by
  have hstep : ∀ k (on : Bool) (l : List (Opt V)) (i : Nat), (setSelAttr true s k on l)[i]? =
      (l[i]?).map (fun x => if i = k ∧ x.dflt ≠ on then (if x.dirty then { x with dflt := on } else { x with dflt := on, sel := on }) else x) := by
    intro k on l i
    unfold setSelAttr askReset
    split
    · rename_i hk
      by_cases hik : i = k
      · subst hik; rw [hk]; rfl
      · simp [hik]
    · rename_i x hx
      have hlen := (List.getElem?_eq_some_iff.mp hx).1
      by_cases hik : i = k
      · subst hik
        rw [hx]
        by_cases hd : x.dflt = on
        · simp [hd, hx]
        · by_cases hi : x.dirty = true
          · simp [hd, hi, List.getElem?_set_self hlen]
          · simp [hd, hi, List.getElem?_set_self hlen]
      · by_cases hd : x.dflt = on
        · simp [hd, hik]
        · by_cases hi : x.dirty = true
          · simp [hd, hi, hik, List.getElem?_set_ne (Ne.symm hik)]
          · simp [hd, hi, hik, List.getElem?_set_ne (Ne.symm hik)]
  have key : ∀ k, k ≤ os.length → (markLoop S true s d os k)[j]? = some (if j < k ∧ o.dflt ≠ dfltMatch S true d o then
      (if o.dirty then { o with dflt := dfltMatch S true d o } else { o with dflt := dfltMatch S true d o, sel := dfltMatch S true d o }) else o) := by
    intro k
    induction k with
    | zero => intro _; simp [markLoop, hj]
    | succ k ih =>
      intro hk
      have hkl : k < os.length := hk
      unfold markLoop; simp only [List.getElem?_eq_getElem hkl]
      rw [hstep, ih (by omega)]
      by_cases hjk : j = k
      · subst hjk
        have ho : os[j] = o := by rw [List.getElem?_eq_getElem hkl] at hj; exact Option.some.inj hj
        simp [ho]
      · have : (j < k + 1) ↔ (j < k) := by omega
        simp [hjk, this]
  have he : applyDefault S true s false d os = markLoop S true s d os os.length := by unfold applyDefault; simp [hv]
  rw [he, key _ (Nat.le_refl _)]
  refine ⟨_, rfl, ?_⟩
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  by_cases h1 : o.dflt = dfltMatch S true d o
  · simp [h1]
  · by_cases h2 : o.dirty = true
    · simp [h1, h2, hjl]
    · simp [h1, h2, hjl]

section
variable [DecidableEq V]

/-! ## The marks in every run -/

/-- The invariant: the `selected` attributes are those of the default value, or the options have changed since. -/
def Marks (S : SelOps V) (s : SelSt V) : Prop :=
  ∀ d, get "defaultValue" s.attrs = some d → dfltValid S s.mult d = true → s.pend = true ∨ MarksEq S s.mult d s.opts

omit [DecidableEq V] in
theorem withDflt_marks (S : SelOps V) (m s pr : Bool) (l : List (String × V)) (os : List (Opt V)) {d : V}
    (hd : get "defaultValue" l = some d) (hv : dfltValid S m d = true) : MarksEq S m d (withDflt S m s pr l os) := by
  unfold withDflt; rw [hd]; exact applyDefault_marks S m s pr d os hv

theorem mount_marks (S : SelOps V) (T : SelT V) (σ : Store V) : Marks S (mountSel S T σ).1 := by
  intro d hd hv
  right
  exact (withDflt_marks S _ T.size1 false _ _ hd hv).core (withValue_core S _ _ _ _)

theorem update_marks {S : SelOps V} {T : SelT V} (hk : Keyed T) (σ : Store V) {s : SelSt V} (h : Marks S s) :
    Marks S (updateSel S T σ s).1 := by
  intro d hd hv
  have hd' : get "defaultValue" (carry S.J s.attrs (T.attrsOf S.J σ)) = some d := hd
  have hv' : dfltValid S (multOf S.J (carry S.J s.attrs (T.attrsOf S.J σ))) d = true := hv
  cases hc : changed S.J s.opts (render S.J s.opts (T.opts σ)) with
  | true => left; rw [update_pend, hc, Bool.or_true]
  | false =>
    obtain ⟨h1, h2⟩ := moved_of_changed hc
    suffices hs : s.pend = true ∨ MarksEq S (multOf S.J (carry S.J s.attrs (T.attrsOf S.J σ))) d
        (defaulted S T σ (carry S.J s.attrs (T.attrsOf S.J σ)) s) by
      rcases hs with hs | hs
      · left; rw [update_pend, hs, Bool.true_or]
      · right; exact hs.core (updateSel_opts_core S T σ s)
    unfold defaulted; dsimp only
    split
    · rename_i he
      rw [he.2] at hv' ⊢
      rcases h d (by rw [← he.1]; exact hd') hv' with h3 | h3
      · exact .inl h3
      · right
        refine MarksEq.core (l := render S.J s.opts (T.opts σ)) ?_ (listed_core S T σ _ s)
        have h4 := congrArg (List.map (·.2.1)) (render_marks S.J h1 (hk σ))
        rw [List.map_map, List.map_map] at h4
        have h5 : (render S.J s.opts (T.opts σ)).map (·.dflt) = s.opts.map (·.dflt) := h4
        unfold MarksEq at *
        rw [h5, h3]; exact dfltMatch_ov S s.mult d h2
    · exact .inr (withDflt_marks S _ T.size1 true _ _ hd' hv')

omit [DecidableEq V] in
theorem observe_marks (S : SelOps V) (T : SelT V) {s : SelSt V} (h : Marks S s) : Marks S (observe S T s).1 ∧
    ∀ d, get "defaultValue" s.attrs = some d → dfltValid S s.mult d = true → MarksEq S s.mult d (observe S T s).1.opts := by
  have key : ∀ d, get "defaultValue" s.attrs = some d → dfltValid S s.mult d = true → MarksEq S s.mult d (observe S T s).1.opts := by
    intro d hd hv
    unfold observe; split
    · exact (withDflt_marks S _ T.size1 false _ _ hd hv).core (withValue_core S _ _ _ _)
    · rename_i hp
      rcases h d hd hv with h1 | h1
      · exact absurd h1 hp
      · exact h1
  obtain ⟨h1, h2, _⟩ := observe_frame S T s
  refine ⟨fun d hd hv => .inr ?_, key⟩
  rw [h1] at hd; rw [h2] at hv ⊢; exact key d hd hv

theorem marks_after (S : SelOps V) {T : SelT V} (hk : Keyed T) (σ : Store V) (l : List (Step V)) : Marks S (after S T σ l).st := by
  refine run_inv (fun p => Marks S p.st) (fun _ _ h => h) (fun p ks h d hd hv => ?_) (fun p h d hd hv => ?_) (fun p h => update_marks hk _ h)
    (fun p h => (observe_marks S T h).1) l _ (mount_marks S T σ)
  · exact (h d hd hv).imp id (fun h => h.core (pick_core _ _ _))
  · exact (h d hd hv).imp id (fun h => h.core (resetOpts_core _ _ _))

theorem tick_seen (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) :
    (after S T σ (l ++ [.tick])).vars = (after S T σ l).vars ∧ (after S T σ (l ++ [.tick])).seen = (after S T σ l).vars ∧
    (after S T σ (l ++ [.tick])).st.pend = false := by
  unfold after; rw [run_append]; exact ⟨rfl, rfl, (observe_frame S T _).2.2.2⟩

/-- **html.select.default-value**, the marks: in every run, once a tick has run, exactly the options that match the value `d` of the
    `defaultValue` attribute in the current state have the `selected` attribute: without `multiple` those whose value is the same
    as `d` (SameValue); with it those whose value the array `d` includes, and none if `d` is undefined or null. This holds
    after changes of the default value, of the `multiple` attribute and of the options. -/
theorem default_marks (S : SelOps V) {T : SelT V} (hk : Keyed T) (σ : Store V) (l : List (Step V)) {d : V} :
    let p := after S T σ (l ++ [.tick])
    get "defaultValue" (T.attrsOf S.J p.vars) = some d → dfltValid S p.st.mult d = true →
      ∀ o ∈ p.st.opts, (o.dflt = true ↔ if p.st.mult then S.J.nullish d = false ∧ S.J.includes d (o.ov S.J) = true
        else S.J.same (o.ov S.J) d = true) := by
  intro p hd hv o ho
  obtain ⟨h1, h2, h3⟩ := tick_seen S T σ l
  have hd' := attr_seen S T σ (l ++ [.tick]) (n := "defaultValue") (v := d) (by rw [h2, ← h1]; exact hd)
  rcases marks_after S hk σ (l ++ [.tick]) d hd' hv with h | h
  · rw [h3] at h; cases h
  · have h4 : o.dflt = dfltMatch S p.st.mult d o := List.map_inj_left.mp h o ho
    rw [h4]; unfold dfltMatch
    split <;> simp

/-! ## The initial selection -/

/-- **html.select.default-value**, the initial selection: let a `select` have a default value `d`, no value that counts, and no option
    with a `selected` attribute of its own. If an option matches `d`, then after the mount an option is selected, and every
    selected option matches; with `multiple`, exactly the options that match are selected. -/
theorem default_initial (S : SelOps V) (T : SelT V) (σ : Store V) {d : V} (hd : get "defaultValue" (T.attrsOf S.J σ) = some d)
    (hv : known S (T.attrsOf S.J σ) = none) (hn : ∀ kt ∈ T.opts σ, kt.2.selAttr = false)
    (hdv : dfltValid S (multOf S.J (T.attrsOf S.J σ)) d = true)
    (hm : ∃ kt ∈ T.opts σ, dfltMatch S (multOf S.J (T.attrsOf S.J σ)) d (mkOpt S.J kt.1 kt.2) = true) :
    let p := mount S T σ
    (∃ o ∈ p.st.opts, o.sel = true) ∧ (∀ o ∈ p.st.opts, o.sel = true → dfltMatch S p.st.mult d o = true) ∧
      (p.st.mult = true → ∀ o ∈ p.st.opts, o.sel = dfltMatch S p.st.mult d o) := by
  intro p
  have h := created_default (c := ⟨multOf S.J (T.attrsOf S.J σ), T.size1, T.opts, some (fun _ => d)⟩) (f := fun _ => d) rfl S σ hn hdv hm
  have h1 : p.st.opts = (createSel S σ ⟨multOf S.J (T.attrsOf S.J σ), T.size1, T.opts, some (fun _ => d)⟩).opts := by
    show (mountSel S T σ).1.opts = _
    unfold mountSel withValue withDflt; dsimp only; rw [hv, hd]; rfl
  rw [h1]; exact h

/-! ## Changes of the default value -/

/-- **html.select.default-value**, a change: in every run, a flush that changes neither the options nor `multiple` and applies no value
    keeps the selection, whatever the default value becomes and whether or not the user has changed the selection. The marks are
    updated (`default_marks`). -/
theorem default_change (S : SelOps V) {T : SelT V} (hk : Keyed T) (σ : Store V) (l : List (Step V)) :
    let p := after S T σ l
    let q := after S T σ (l ++ [.flush])
    p.st.opts.map (·.key) = (T.opts p.vars).map (·.1) → q.st.mult = p.st.mult →
      applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = false →
      q.st.opts.map (·.sel) = p.st.opts.map (·.sel) := by
  intro p q h1 h2 h3
  have hq : q = flush S T p := by show run S T _ (l ++ [.flush]) = _; rw [run_append]; rfl
  rw [hq] at h2 ⊢
  have h4 : (flush S T p).st.opts = defaulted S T p.vars (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) p.st := by
    show (updateSel S T p.vars p.st).1.opts = _
    unfold updateSel; dsimp only; rw [h3]; rfl
  rw [h4]
  exact defaulted_kept S hk _ _ _ h2 (by unfold moved; rw [h1]; simp)

omit [DecidableEq V] in
theorem reset_sel (S : SelOps V) (m s : Bool) (d : V) {os : List (Opt V)} (h : MarksEq S m d os) :
    (m = true → ∀ o ∈ resetOpts m s os, o.sel = dfltMatch S m d o) ∧
    ((∃ o ∈ os, dfltMatch S m d o = true) → (∃ o ∈ resetOpts m s os, o.sel = true) ∧
      ∀ o ∈ resetOpts m s os, o.sel = true → dfltMatch S m d o = true) := by
  have hbase : ∀ o ∈ os.map (fun o : Opt V => { o with sel := o.dflt, dirty := false }), o.sel = dfltMatch S m d o := by
    intro o ho
    obtain ⟨o', h1, rfl⟩ := List.mem_map.mp ho
    exact (List.map_inj_left.mp h o' h1 : o'.dflt = dfltMatch S m d o')
  constructor
  · intro hm o ho
    unfold resetOpts askReset at ho; rw [ite_eq_left hm] at ho
    exact hbase o ho
  · rintro ⟨o, h1, h2⟩
    have hany : (os.map (fun o : Opt V => { o with sel := o.dflt, dirty := false })).any (·.sel) = true := by
      refine List.any_eq_true.mpr ⟨_, List.mem_map_of_mem h1, ?_⟩
      exact (List.map_inj_left.mp h o h1).trans h2
    unfold resetOpts askReset
    split
    · obtain ⟨x, h3, h4⟩ := List.any_eq_true.mp hany
      exact ⟨⟨x, h3, h4⟩, fun o ho hs => by rw [← hbase o ho]; exact hs⟩
    · constructor
      · rw [← keepLast_any] at hany
        obtain ⟨x, h3, h4⟩ := List.any_eq_true.mp hany
        exact ⟨x, h3, h4⟩
      · intro o ho hs
        rw [← hbase o (keepLast_mem ho hs)]; exact hs

/-- **html.select.default-value**, a form reset: in every run, a reset of the form after a tick selects by the current default value
    `d`: with `multiple` exactly the options that match, and otherwise, if an option matches, one of those that match. -/
theorem default_reset (S : SelOps V) {T : SelT V} (hk : Keyed T) (σ : Store V) (l : List (Step V)) {d : V} :
    let p := after S T σ (l ++ [.tick])
    let q := after S T σ (l ++ [.tick, .reset])
    get "defaultValue" (T.attrsOf S.J p.vars) = some d → dfltValid S p.st.mult d = true →
      (p.st.mult = true → ∀ o ∈ q.st.opts, o.sel = dfltMatch S p.st.mult d o) ∧
      ((∃ o ∈ p.st.opts, dfltMatch S p.st.mult d o = true) → (∃ o ∈ q.st.opts, o.sel = true) ∧
        ∀ o ∈ q.st.opts, o.sel = true → dfltMatch S p.st.mult d o = true) := by
  intro p q hd hv
  obtain ⟨h1, h2, h3⟩ := tick_seen S T σ l
  have hd' := attr_seen S T σ (l ++ [.tick]) (n := "defaultValue") (v := d) (by rw [h2, ← h1]; exact hd)
  have hq : q.st.opts = resetOpts p.st.mult T.size1 p.st.opts := by
    show (after S T σ (l ++ [.tick, .reset])).st.opts = _
    rw [show l ++ [Step.tick, .reset] = (l ++ [.tick]) ++ [.reset] by simp]
    unfold after; rw [run_append]; rfl
  rw [hq]
  rcases marks_after S hk σ (l ++ [.tick]) d hd' hv with h | h
  · rw [h3] at h; cases h
  · exact reset_sel S _ T.size1 d h

/-! ## Options that are created later -/

/-- The options after a tick that moves options in a `select` with an unchanged default value and no value. -/
theorem default_tick (S : SelOps V) {T : SelT V} (hv : NoValue S T) (σ : Store V) (l : List (Step V)) {d : V} :
    let p := after S T σ l
    let q := after S T σ (l ++ [.tick])
    p.st.pend = false → get "defaultValue" p.st.attrs = some d → get "defaultValue" (T.attrsOf S.J p.vars) = some d →
      q.st.mult = p.st.mult → p.st.opts.map (·.key) ≠ (T.opts p.vars).map (·.1) →
      q.st.opts = applyDefault S p.st.mult T.size1 false d (askReset p.st.mult T.size1 (arrive p.st.mult p.st.opts (render S.J p.st.opts (T.opts p.vars)))) := by
  intro p q h1 h2 h3 h4 h5
  have hq : q = micro S T (flush S T (micro S T p)) := by show run S T _ (l ++ [.tick]) = _; rw [run_append]; rfl
  have hmi : micro S T p = p := by
    have : observe S T p.st = (p.st, false) := by unfold observe; rw [ite_eq_right (by rw [h1]; simp)]
    unfold micro; rw [this]; rfl
  rw [hmi] at hq
  have hdn : get "defaultValue" (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = some d := by rw [get_carry, h3]; rfl
  have hap : applies S T p.st.attrs (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = false := by
    unfold applies; rw [(noValue_after hv σ l).2.2 p.vars, (noValue_after hv σ l).1]; simp
  have hmu : multOf S.J (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = p.st.mult := by
    rw [← h4, hq]; exact ((observe_frame S T (flush S T p).st).2.1).symm
  have hmo : moved p.st.opts (T.opts p.vars) = true := by unfold moved; simpa using h5
  have hfo : (flush S T p).st.opts = askReset p.st.mult T.size1 (arrive p.st.mult p.st.opts (render S.J p.st.opts (T.opts p.vars))) := by
    show (updateSel S T p.vars p.st).1.opts = _
    unfold updateSel; dsimp only; rw [hap]
    show defaulted S T p.vars _ p.st = _
    unfold defaulted; dsimp only
    rw [ite_eq_left ⟨by rw [hdn, h2], hmu⟩, hmu]
    unfold listed; dsimp only; rw [hmo]; rfl
  have hfp : (flush S T p).st.pend = true := by
    show (p.st.pend || changed _ _ _) = true
    rw [Bool.or_eq_true]; right
    unfold changed; rw [Bool.or_eq_true]; left
    have : (render S.J p.st.opts (T.opts p.vars)).map (·.key) = (T.opts p.vars).map (·.1) := by
      have := congrArg (List.map (·.key)) (render_fix S.J p.st.opts (T.opts p.vars))
      rw [List.map_map, List.map_map] at this; exact this
    rw [this]; simpa using h5
  have hfc : (flush S T p).st.cur = none := by
    have := (noValue_after hv σ (l ++ [.flush])).2.1
    unfold after at this; rw [run_append] at this; exact this
  rw [hq]
  show (observe S T (flush S T p).st).1.opts = _
  unfold observe; rw [ite_eq_left hfp]; dsimp only
  unfold withDflt withValue
  rw [hfc, show get "defaultValue" (flush S T p).st.attrs = some d from hdn, show (flush S T p).st.mult = p.st.mult from hmu, hfo]

/-- An option element that the update creates: it has the `selected` attribute only if the template gives it, and is not dirty. -/
theorem render_new (J : JsOps V) (m s : Bool) {old : List (Opt V)} {ts : List (V × OptT V)} {j : Nat} {k : V} {t : OptT V}
    (hj : ts[j]? = some (k, t)) (hk : k ∉ old.map (·.key)) :
    ∃ o, (askReset m s (arrive m old (render J old ts)))[j]? = some o ∧ o.dflt = t.selAttr ∧ o.dirty = false ∧ o.ov J = optVal J t := by
  have hr : (render J old ts)[j]? = some (mkOpt J k t) := by
    unfold render; rw [List.getElem?_map, hj]
    have : old.find? (fun o => o.key = k) = none := by
      rw [List.find?_eq_none]; intro o ho h; exact hk (List.mem_map.mpr ⟨o, ho, by simpa using h⟩)
    simp only [Option.map_some, this]
  have h1 := congrArg (fun l => l[j]?) ((askReset_core m s (arrive m old (render J old ts))).trans (arrive_map Opt.core (fun _ => rfl) _ _ _))
  have h2 := congrArg (fun l => l[j]?) ((askReset_dirty m s (arrive m old (render J old ts))).trans (arrive_map (·.dirty) (fun _ => rfl) _ _ _))
  simp only [List.getElem?_map, hr, Option.map_some] at h1 h2
  cases ho : (askReset m s (arrive m old (render J old ts)))[j]? with
  | none => rw [ho] at h1; cases h1
  | some o =>
    rw [ho] at h1 h2
    exact ⟨o, rfl, dflt_of_core (Option.some.inj h1), Option.some.inj h2, (ov_of_core J (o' := mkOpt J k t) (Option.some.inj h1)).trans rfl⟩

/-- **html.select.default-value**, a new option without `multiple`: in every run of a `select` with the default value `d` and without a
    value, let a tick create an option that matches `d`. After the tick exactly one option is selected, and it matches `d`; this
    holds also if the user has changed the selection before (HTML: the option gets the `selected` attribute while it is not
    dirty). -/
theorem default_inserted (S : SelOps V) {T : SelT V} (hv : NoValue S T) (σ : Store V) (l : List (Step V)) {d : V} {j : Nat} {k : V}
    {t : OptT V} :
    let p := after S T σ l
    let q := after S T σ (l ++ [.tick])
    p.st.pend = false → get "defaultValue" p.st.attrs = some d → get "defaultValue" (T.attrsOf S.J p.vars) = some d →
      p.st.mult = false → q.st.mult = false →
      (T.opts p.vars)[j]? = some (k, t) → k ∉ p.st.opts.map (·.key) → t.selAttr = false → S.J.same (optVal S.J t) d = true →
      ∃ n, (∃ o, q.st.opts[n]? = some o ∧ S.J.same (o.ov S.J) d = true) ∧ ∀ (i : Nat) x, q.st.opts[i]? = some x → (x.sel = true ↔ i = n) := by
  intro p q h1 h2 h3 h4 h5 hj hk hs hm
  have hne : p.st.opts.map (·.key) ≠ (T.opts p.vars).map (·.1) := by
    intro h; apply hk; rw [h]; exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hj, rfl⟩
  have hq := default_tick S hv σ l h1 h2 h3 (h5.trans h4.symm) hne
  have hq' : q.st.opts = applyDefault S p.st.mult T.size1 false d (askReset p.st.mult T.size1 (arrive p.st.mult p.st.opts (render S.J p.st.opts (T.opts p.vars)))) := hq
  rw [h4] at hq'
  obtain ⟨o, g1, g2, g3, g4⟩ := render_new S.J false T.size1 hj hk
  generalize hos : askReset false T.size1 (arrive false p.st.opts (render S.J p.st.opts (T.opts p.vars))) = os at hq' g1
  -- the last such option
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
  obtain ⟨n, x, a1, a2, a3, a4, a5⟩ := hlast _ j o rfl g1 (g2.trans hs) g3 (by
    unfold dfltMatch; simp only [Bool.false_eq_true, ite_false]; rw [g4]; exact hm)
  have hnew := applyDefault_new S T.size1 d os a1 a2 a3 a4 a5
  rw [hq']
  refine ⟨n, ?_, hnew⟩
  have hov := congrArg (fun l => l[n]?) (applyDefault_ov S false T.size1 false d os)
  simp only [List.getElem?_map, a1, Option.map_some] at hov
  cases hy : (applyDefault S false T.size1 false d os)[n]? with
  | none => rw [hy] at hov; cases hov
  | some y =>
    rw [hy] at hov
    refine ⟨y, rfl, ?_⟩
    rw [show y.ov S.J = x.ov S.J from Option.some.inj hov]
    unfold dfltMatch at a4; simpa using a4

/-- **html.select.default-value**, a new option with `multiple`: likewise a new option is selected exactly when `d` includes its
    value. -/
theorem default_inserted_multiple (S : SelOps V) {T : SelT V} (hv : NoValue S T) (σ : Store V) (l : List (Step V)) {d : V} {j : Nat}
    {k : V} {t : OptT V} :
    let p := after S T σ l
    let q := after S T σ (l ++ [.tick])
    p.st.pend = false → get "defaultValue" p.st.attrs = some d → get "defaultValue" (T.attrsOf S.J p.vars) = some d →
      p.st.mult = true → q.st.mult = true → dfltValid S true d = true →
      (T.opts p.vars)[j]? = some (k, t) → k ∉ p.st.opts.map (·.key) → t.selAttr = false →
      ∃ x, q.st.opts[j]? = some x ∧ (x.sel = true ↔ S.J.nullish d = false ∧ S.J.includes d (optVal S.J t) = true) := by
  intro p q h1 h2 h3 h4 h5 hdv hj hk hs
  have hne : p.st.opts.map (·.key) ≠ (T.opts p.vars).map (·.1) := by
    intro h; apply hk; rw [h]; exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hj, rfl⟩
  have hq : q.st.opts = applyDefault S p.st.mult T.size1 false d (askReset p.st.mult T.size1 (arrive p.st.mult p.st.opts (render S.J p.st.opts (T.opts p.vars)))) :=
    default_tick S hv σ l h1 h2 h3 (h5.trans h4.symm) hne
  rw [h4] at hq
  obtain ⟨o, g1, g2, g3, g4⟩ := render_new S.J true T.size1 hj hk
  obtain ⟨x, h6, h7⟩ := applyDefault_new_multiple S T.size1 d _ hdv g1
  refine ⟨x, by rw [hq]; exact h6, ?_⟩
  have hos : o.sel = false := by
    rw [arrive_multiple] at g1
    have ho : (render S.J p.st.opts (T.opts p.vars))[j]? = some o := g1
    unfold render at ho; rw [List.getElem?_map, hj] at ho
    have : p.st.opts.find? (fun o => o.key = k) = none := by
      rw [List.find?_eq_none]; intro o ho h; exact hk (List.mem_map.mpr ⟨o, ho, by simpa using h⟩)
    simp only [Option.map_some, this] at ho
    rw [← Option.some.inj ho]; exact hs
  have hmt : dfltMatch S true d o = (!S.J.nullish d && S.J.includes d (optVal S.J t)) := by unfold dfltMatch; rw [g4]; rfl
  rw [h7]
  split
  · rename_i hc
    rcases hc with hc | hc
    · rw [hos]; rw [g2, hs, hmt] at hc
      constructor
      · intro h; cases h
      · intro ⟨a, b⟩; rw [a, b] at hc; cases hc
    · rw [g3] at hc; cases hc
  · rw [hmt]; simp

/-- **html.select.default-value**, options that change without a new match: if after the update of the options their `selected`
    attributes are those of the default value already (no new option matches, and no option that stays has another value), the
    default value changes nothing: an option that stays keeps its selectedness, also one that the user has chosen, up to the
    algorithm of the host. -/
theorem default_not_inserted (S : SelOps V) {T : SelT V} (hv : NoValue S T) (σ : Store V) (l : List (Step V)) {d : V} :
    let p := after S T σ l
    let q := after S T σ (l ++ [.tick])
    p.st.pend = false → get "defaultValue" p.st.attrs = some d → get "defaultValue" (T.attrsOf S.J p.vars) = some d →
      q.st.mult = p.st.mult → p.st.opts.map (·.key) ≠ (T.opts p.vars).map (·.1) →
      MarksEq S p.st.mult d (render S.J p.st.opts (T.opts p.vars)) →
      q.st.opts = askReset p.st.mult T.size1 (arrive p.st.mult p.st.opts (render S.J p.st.opts (T.opts p.vars))) := by
  intro p q h1 h2 h3 h4 h5 h6
  have hq : q.st.opts = _ := default_tick S hv σ l h1 h2 h3 h4 h5
  rw [hq]
  exact applyDefault_id S _ _ d _ (h6.core ((askReset_core _ _ _).trans (arrive_map Opt.core (fun _ => rfl) _ _ _)))

end

end SvelteRender.Pkg02Markup14
