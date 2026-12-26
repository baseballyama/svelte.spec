/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: facts about lists of options.

  * `Opt.core`: an option without its selectedness and its dirtiness; the algorithms of the host and SelectOptions keep it.
  * `applyDefault_core`, `applyDefault_sel`: what a `defaultValue` does to the `selected` attributes and to the selection
    (bind.select.default-value).
  * `wanted`, `wanted_single`: the selection that SelectOptions gives (`selectOptions_sel`).
  * `readSel_single`, `readSel_multiple`: what ReadSelection gives (bind.select.change-event, bind.select.multiple).
  * `quiet`: an update of the options that the runtime does not observe changes neither the option values nor the selection.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06Page

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit Err upd setEl setChecked toBound)

variable {V : Type}

/-- An option without its selectedness and its dirtiness. -/
def Opt.core (o : Opt V) : Opt V := { o with sel := false, dirty := false }

@[simp] theorem core_ov (J : JsOps V) (o : Opt V) : o.core.ov J = o.ov J := rfl
@[simp] theorem core_off (o : Opt V) : o.off.core = o.core := rfl

theorem ov_of_core (J : JsOps V) {o o' : Opt V} (h : o.core = o'.core) : o.ov J = o'.ov J := by
  rw [← core_ov J o, h, core_ov]

theorem dflt_of_core {o o' : Opt V} (h : o.core = o'.core) : o.dflt = o'.dflt := congrArg (·.dflt) h
theorem key_of_core {o o' : Opt V} (h : o.core = o'.core) : o.key = o'.key := congrArg (·.key) h
theorem mem_of_core {o o' : Opt V} (h : o.core = o'.core) : o.mem = o'.mem := congrArg (·.mem) h

/-- A function of the cores has the same values on lists with the same cores. -/
theorem map_of_core {α : Type} (f : Opt V → α) (hf : ∀ o, f o.core = f o) {l l' : List (Opt V)}
    (h : l.map Opt.core = l'.map Opt.core) : l.map f = l'.map f := by
  have : ∀ l : List (Opt V), l.map f = (l.map Opt.core).map f := by
    intro l; rw [List.map_map]; exact List.map_congr_left (fun o _ => (hf o).symm)
  rw [this l, this l', h]

/-! ## The host -/

theorem map_off_core (os : List (Opt V)) : (os.map Opt.off).map Opt.core = os.map Opt.core := by
  rw [List.map_map]; exact List.map_congr_left (fun o _ => rfl)

theorem keepLast_core (os : List (Opt V)) : (keepLast os).map Opt.core = os.map Opt.core := by
  induction os with
  | nil => rfl
  | cons o os ih => unfold keepLast; rw [List.map_cons, List.map_cons, ih]; split <;> rfl

theorem selectFirst_core (os : List (Opt V)) : (selectFirst os).map Opt.core = os.map Opt.core := by
  induction os with
  | nil => rfl
  | cons o os ih => unfold selectFirst; split
                    · rfl
                    · rw [List.map_cons, List.map_cons, ih]

/-- The selectedness setting algorithm changes only the selectedness (HTML). -/
theorem askReset_core (m s : Bool) (os : List (Opt V)) : (askReset m s os).map Opt.core = os.map Opt.core := by
  unfold askReset; repeat' split
  · rfl
  · exact keepLast_core os
  · exact selectFirst_core os
  · rfl

theorem choose_core (q : Opt V → Bool) (os : List (Opt V)) : (choose q os).map Opt.core = os.map Opt.core := by
  induction os with
  | nil => rfl
  | cons o os ih => unfold choose; split
                    · rw [List.map_cons, List.map_cons, map_off_core]; rfl
                    · rw [List.map_cons, List.map_cons, ih]; rfl

theorem resetOpts_core (m s : Bool) (os : List (Opt V)) : (resetOpts m s os).map Opt.core = os.map Opt.core := by
  unfold resetOpts; rw [askReset_core, List.map_map]; exact List.map_congr_left (fun o _ => rfl)

theorem pick_core (m : Bool) (ks : List Nat) (os : List (Opt V)) : (pick m ks os).map Opt.core = os.map Opt.core := by
  unfold pick
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases os[j]? with
  | none => rfl
  | some o => simp only [Option.map_some]; split <;> rfl

theorem setSelAttr_core (m s : Bool) (k : Nat) (on : Bool) (os : List (Opt V)) (j : Nat) :
    ((setSelAttr m s k on os)[j]?).map Opt.core =
      (os[j]?).map (fun o => if j = k then { o.core with dflt := on } else o.core) := by
  have hget : ∀ (l l' : List (Opt V)), l.map Opt.core = l'.map Opt.core → (l[j]?).map Opt.core = (l'[j]?).map Opt.core := by
    intro l l' h; rw [← List.getElem?_map, ← List.getElem?_map, h]
  unfold setSelAttr
  split
  · rename_i hk
    by_cases hj : j = k
    · subst hj; rw [hk]; rfl
    · simp [hj]
  · rename_i o hk
    split
    · rename_i hd
      by_cases hj : j = k
      · subst hj; rw [hk]
        have : o.dflt = on := by simpa using hd
        simp only [Option.map_some, ite_true, ← this]; rfl
      · simp [hj]
    · split
      · by_cases hj : j = k
        · subst hj
          have hlt : j < os.length := (List.getElem?_eq_some_iff.mp hk).1
          rw [List.getElem?_set_self hlt, hk]; simp; rfl
        · rw [List.getElem?_set_ne (Ne.symm hj)]; simp [hj]
      · rw [hget _ _ (askReset_core m s _)]
        have hbase : ∀ l : List (Opt V), l.map Opt.core = os.map Opt.core → l.length = os.length →
            ((l.set k { o with dflt := on, sel := on })[j]?).map Opt.core =
              (os[j]?).map (fun o => if j = k then { o.core with dflt := on } else o.core) := by
          intro l hl hlen
          by_cases hj : j = k
          · subst hj
            have hlt : j < l.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
            rw [List.getElem?_set_self hlt, hk]; simp; rfl
          · rw [List.getElem?_set_ne (Ne.symm hj), hget _ _ hl]; simp [hj]
        split
        · exact hbase _ (map_off_core os) (by simp)
        · exact hbase _ rfl rfl

/-! ## The default value -/

theorem dfltMatch_core (S : SelOps V) (m : Bool) (d : V) (o : Opt V) : dfltMatch S m d o.core = dfltMatch S m d o := rfl

theorem markLoop_core (S : SelOps V) (m s : Bool) (d : V) (os : List (Opt V)) : ∀ k, k ≤ os.length → ∀ j : Nat,
    ((markLoop S m s d os k)[j]?).map Opt.core =
      (os[j]?).map (fun o => if j < k then { o.core with dflt := dfltMatch S m d o } else o.core) := by
  intro k
  induction k with
  | zero => intro _ j; simp [markLoop]
  | succ k ih =>
    intro hk j
    have hkl : k < os.length := hk
    unfold markLoop
    simp only [List.getElem?_eq_getElem hkl]
    rw [setSelAttr_core]
    have h1 := ih (by omega) j
    cases ho : (markLoop S m s d os k)[j]? with
    | none =>
      rw [ho] at h1
      cases ho' : os[j]? with
      | none => rfl
      | some o => rw [ho'] at h1; cases h1
    | some x =>
      rw [ho] at h1
      cases ho' : os[j]? with
      | none => rw [ho'] at h1; cases h1
      | some o =>
        rw [ho'] at h1
        simp only [Option.map_some, Option.some.injEq] at h1 ⊢
        by_cases hj : j = k
        · subst hj
          simp only [Nat.lt_irrefl, ite_false] at h1
          have : os[j] = o := by
            rw [List.getElem?_eq_getElem hkl] at ho'; exact Option.some.inj ho'
          simp only [ite_true, Nat.lt_succ_self, h1, this]
        · simp only [hj, ite_false]
          rw [h1]
          have : (j < k + 1) = (j < k) := by apply propext; omega
          simp only [this]

/-- The options after a `defaultValue`, apart from the selection (bind.select.default-value). -/
def marked (S : SelOps V) (m : Bool) (d : V) (o : Opt V) : Opt V := { o.core with dflt := dfltMatch S m d o }

theorem markAll_core (S : SelOps V) (m s : Bool) (d : V) (os : List (Opt V)) :
    (markLoop S m s d os os.length).map Opt.core = os.map (marked S m d) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map, markLoop_core S m s d os _ (Nat.le_refl _) j]
  cases ho : os[j]? with
  | none => rfl
  | some o =>
    have : j < os.length := (List.getElem?_eq_some_iff.mp ho).1
    simp [this, marked]

theorem restore_core (l os : List (Opt V)) (h : l.length = os.length) : (restore l os).map Opt.core = l.map Opt.core := by
  unfold restore
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipWith]
  cases h1 : l[j]? with
  | none => rfl
  | some o =>
    have : j < os.length := by rw [← h]; exact (List.getElem?_eq_some_iff.mp h1).1
    rw [List.getElem?_eq_getElem this]
    simp only [Option.map_some, Option.some.injEq]
    split <;> rfl

theorem restore_sel (l os : List (Opt V)) (h : l.length = os.length) : (restore l os).map (·.sel) = os.map (·.sel) := by
  unfold restore
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipWith]
  cases h1 : os[j]? with
  | none => cases l[j]? <;> rfl
  | some o =>
    have : j < l.length := by rw [h]; exact (List.getElem?_eq_some_iff.mp h1).1
    rw [List.getElem?_eq_getElem this]
    simp only [Option.map_some, Option.some.injEq]
    split
    · rename_i h2; simpa using h2
    · rfl

theorem markAll_length (S : SelOps V) (m s : Bool) (d : V) (os : List (Opt V)) :
    (markLoop S m s d os os.length).length = os.length := by
  simpa using congrArg List.length (markAll_core S m s d os)

/-- **A `defaultValue` marks exactly the options that match it** (bind.select.default-value, html.select.default-value): it changes
    nothing else than the `selected` attributes, the selectedness and the dirtiness. A value that is not valid changes
    nothing. -/
theorem applyDefault_core (S : SelOps V) (m s pr : Bool) (d : V) (os : List (Opt V)) :
    (applyDefault S m s pr d os).map Opt.core = if dfltValid S m d then os.map (marked S m d) else os.map Opt.core := by
  unfold applyDefault
  cases hv : dfltValid S m d with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    split
    · rw [restore_core _ _ (markAll_length S m s d os), markAll_core]
    · exact markAll_core S m s d os

/-- Every option has the attribute exactly when it matches. -/
theorem applyDefault_dflt (S : SelOps V) (m s pr : Bool) (d : V) (os : List (Opt V)) (hv : dfltValid S m d = true) :
    ∀ o ∈ applyDefault S m s pr d os, o.dflt = dfltMatch S m d o := by
  intro o ho
  have h := applyDefault_core S m s pr d os
  rw [ite_eq_left hv] at h
  have h1 : o.core ∈ os.map (marked S m d) := by rw [← h]; exact List.mem_map_of_mem ho
  obtain ⟨o', _, h2⟩ := List.mem_map.mp h1
  have h3 : o.dflt = dfltMatch S m d o' := congrArg (·.dflt) h2.symm
  rw [h3, ← dfltMatch_core S m d o, ← h2]; rfl

/-- What does not depend on the `selected` attribute stays. -/
theorem applyDefault_map {α : Type} (f : Opt V → α) (hf : ∀ o, f o.core = f o) (hd : ∀ o b, f { o with dflt := b } = f o)
    (S : SelOps V) (m s pr : Bool) (d : V) (os : List (Opt V)) : (applyDefault S m s pr d os).map f = os.map f := by
  have h := applyDefault_core S m s pr d os
  have h1 : ∀ l : List (Opt V), l.map f = (l.map Opt.core).map f := by
    intro l; rw [List.map_map]; exact List.map_congr_left (fun o _ => (hf o).symm)
  rw [h1, h]
  split
  · rw [List.map_map]; refine List.map_congr_left (fun o _ => ?_)
    show f (marked S m d o) = f o
    unfold marked; rw [hd, hf]
  · exact (h1 os).symm

theorem applyDefault_ov (S : SelOps V) (m s pr : Bool) (d : V) (os : List (Opt V)) :
    (applyDefault S m s pr d os).map (·.ov S.J) = os.map (·.ov S.J) :=
  applyDefault_map _ (fun _ => rfl) (fun _ _ => rfl) S m s pr d os

/-- **A changed default value keeps the selection** (html.select.default-value). -/
theorem applyDefault_sel (S : SelOps V) (m s : Bool) (d : V) (os : List (Opt V)) :
    (applyDefault S m s true d os).map (·.sel) = os.map (·.sel) := by
  unfold applyDefault
  split
  · rfl
  · exact restore_sel _ _ (markAll_length S m s d os)

/-! ## The selection that a default value gives -/

theorem keepLast_mem {os : List (Opt V)} {o : Opt V} (h : o ∈ keepLast os) (hs : o.sel = true) : o ∈ os := by
  induction os with
  | nil => cases h
  | cons a os ih =>
    unfold keepLast at h
    rcases List.mem_cons.mp h with h | h
    · split at h
      · subst h; cases hs
      · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem keepLast_any (os : List (Opt V)) : (keepLast os).any (·.sel) = os.any (·.sel) := by
  induction os with
  | nil => rfl
  | cons a os ih =>
    unfold keepLast; rw [List.any_cons, ih, List.any_cons]
    split
    · rename_i h; rw [h]; simp
    · rfl

/-- **The default value selects** (bind.select.default-value): let no option of a single `select` be dirty or have the `selected`
    attribute, as when the template gives none, and let an option match the default value. Then after `applyDefault` an option is
    selected, and every selected option matches. -/
theorem default_selects (S : SelOps V) (s : Bool) (d : V) (os : List (Opt V))
    (hn : ∀ o ∈ os, o.dflt = false ∧ o.dirty = false) (hm : ∃ o ∈ os, dfltMatch S false d o = true) :
    let l := applyDefault S false s false d os
    (∃ o ∈ l, o.sel = true) ∧ ∀ o ∈ l, o.sel = true → dfltMatch S false d o = true := by
  have key : ∀ k, k ≤ os.length →
      (∀ o ∈ markLoop S false s d os k, o.dirty = false) ∧
      ((∀ (j : Nat) o, j < k → os[j]? = some o → dfltMatch S false d o = false) ∨
        ((markLoop S false s d os k).any (·.sel) = true ∧
          ∀ o ∈ markLoop S false s d os k, o.sel = true → dfltMatch S false d o = true)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun o ho => (hn o ho).2, .inl (fun j o h => absurd h (Nat.not_lt_zero _))⟩
    | succ k ih =>
      intro hk
      have hkl : k < os.length := hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hc := markLoop_core S false s d os k (by omega) k
      rw [List.getElem?_eq_getElem hkl] at hc
      simp only [Option.map_some, Nat.lt_irrefl, ite_false] at hc
      unfold markLoop
      simp only [List.getElem?_eq_getElem hkl]
      cases hx : (markLoop S false s d os k)[k]? with
      | none => rw [hx] at hc; cases hc
      | some x =>
        rw [hx] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        have hxm : x ∈ markLoop S false s d os k := List.mem_of_getElem? hx
        have hxd : x.dflt = false := by rw [dflt_of_core hc]; exact (hn _ (List.getElem_mem hkl)).1
        have hxm' : dfltMatch S false d x = dfltMatch S false d os[k] := by
          rw [← dfltMatch_core, hc, dfltMatch_core]
        cases hd : dfltMatch S false d os[k] with
        | false =>
          have hs : setSelAttr false s k false (markLoop S false s d os k) = markLoop S false s d os k := by
            unfold setSelAttr; rw [hx]; dsimp only; rw [ite_eq_left (by simp [hxd])]
          rw [hs]
          refine ⟨h1, ?_⟩
          rcases h2 with h2 | h2
          · refine .inl (fun j o hj ho => ?_)
            by_cases hjk : j = k
            · subst hjk; rw [List.getElem?_eq_getElem hkl] at ho; rw [← Option.some.inj ho]; exact hd
            · exact h2 j o (by omega) ho
          · exact .inr h2
        | true =>
          have hlen : k < ((markLoop S false s d os k).map Opt.off).length := by
            rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hx).1
          have hmem : ∀ o ∈ ((markLoop S false s d os k).map Opt.off).set k { x with dflt := true, sel := true },
              o = { x with dflt := true, sel := true } ∨ (o.sel = false ∧ o.dirty = false) := by
            intro o ho
            rcases List.mem_or_eq_of_mem_set ho with h | h
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
              exact .inr ⟨rfl, h1 y hy⟩
            · exact .inl h
          have hany : (((markLoop S false s d os k).map Opt.off).set k { x with dflt := true, sel := true }).any (·.sel) = true := by
            rw [List.any_eq_true]
            exact ⟨_, List.mem_set hlen _, rfl⟩
          have hs : setSelAttr false s k true (markLoop S false s d os k) =
              keepLast (((markLoop S false s d os k).map Opt.off).set k { x with dflt := true, sel := true }) := by
            unfold setSelAttr; rw [hx]; dsimp only
            rw [ite_eq_right (by simp [hxd]), ite_eq_right (by simp [h1 x hxm])]
            unfold askReset
            rw [ite_eq_right (by simp)]
            show (if (((markLoop S false s d os k).map Opt.off).set k { x with dflt := true, sel := true }).any (·.sel) = true then _ else _) = _
            rw [ite_eq_left hany]; rfl
          rw [hs]
          refine ⟨?_, .inr ⟨by rw [keepLast_any, hany], ?_⟩⟩
          · intro o ho
            have key2 : ∀ (l : List (Opt V)), (∀ o ∈ l, o.dirty = false) → ∀ o ∈ keepLast l, o.dirty = false := by
              intro l
              induction l with
              | nil => intro _ o ho; cases ho
              | cons a l ih =>
                intro h o ho
                unfold keepLast at ho
                rcases List.mem_cons.mp ho with ho | ho
                · split at ho
                  · rw [ho]; exact h a List.mem_cons_self
                  · rw [ho]; exact h a List.mem_cons_self
                · exact ih (fun o ho => h o (List.mem_cons_of_mem _ ho)) o ho
            refine key2 _ (fun o ho => ?_) o ho
            rcases hmem o ho with h | h
            · rw [h]; exact h1 x hxm
            · exact h.2
          · intro o ho hs
            rcases hmem o (keepLast_mem ho hs) with h | h
            · rw [h]; show dfltMatch S false d x = true; rw [hxm', hd]
            · rw [h.1] at hs; cases hs
  intro l
  have hl : l = markLoop S false s d os os.length := by
    show applyDefault S false s false d os = _
    unfold applyDefault dfltValid; simp
  obtain ⟨_, h⟩ := key os.length (Nat.le_refl _)
  rw [hl]
  rcases h with h | ⟨h1, h2⟩
  · obtain ⟨o, ho, hmo⟩ := hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
    rw [h j _ hj (List.getElem?_eq_getElem hj)] at hmo; cases hmo
  · exact ⟨List.any_eq_true.mp h1, h2⟩

/-! ## SelectOptions -/

/-- The first position with the property `q`, as a list of Booleans. -/
def firstOnly (q : Opt V → Bool) : List (Opt V) → List Bool
  | [] => []
  | o :: os => if q o then true :: os.map (fun _ => false) else false :: firstOnly q os

/-- The selection that SelectOptions gives for the value `v` (sec-selectoptions): for `multiple` the options whose value `v`
    includes, otherwise the first option whose value is the same as `v`. -/
def wanted (S : SelOps V) (m : Bool) (v : V) (os : List (Opt V)) : List Bool :=
  if m then os.map (fun o => S.J.includes v (o.ov S.J)) else firstOnly (fun o => S.J.same (o.ov S.J) v) os

theorem firstOnly_iff (q : Opt V → Bool) (os : List (Opt V)) (j : Nat) :
    (firstOnly q os)[j]? = some true ↔ ∃ o, os[j]? = some o ∧ q o = true ∧ ∀ i o', i < j → os[i]? = some o' → q o' = false := by
  induction os generalizing j with
  | nil => simp [firstOnly]
  | cons a os ih =>
    unfold firstOnly
    split
    · rename_i ha
      cases j with
      | zero => simp [ha]
      | succ j =>
        simp only [List.getElem?_cons_succ, List.getElem?_map]
        constructor
        · intro h; cases h2 : os[j]? <;> rw [h2] at h <;> simp at h
        · rintro ⟨_, _, _, h⟩; have := h 0 a (by omega) rfl; rw [ha] at this; cases this
    · rename_i ha
      have ha : q a = false := by simpa using ha
      cases j with
      | zero => simp [ha]
      | succ j =>
        simp only [List.getElem?_cons_succ]
        rw [ih j]
        constructor
        · rintro ⟨o, h1, h2, h3⟩
          refine ⟨o, h1, h2, fun i o' hi ho' => ?_⟩
          cases i with
          | zero => simp at ho'; rw [← ho']; exact ha
          | succ i => exact h3 i o' (by omega) (by simpa using ho')
        · rintro ⟨o, h1, h2, h3⟩
          exact ⟨o, h1, h2, fun i o' hi ho' => h3 (i + 1) o' (by omega) (by simpa using ho')⟩

/-- **The selection of a single `select`** (bind.select.options-change, sec-selectoptions step 2): the option at `j` is selected
    exactly when its option value is the same as `v` and no option before it has that property. -/
theorem wanted_single (S : SelOps V) (v : V) (os : List (Opt V)) (j : Nat) :
    (wanted S false v os)[j]? = some true ↔
      ∃ o, os[j]? = some o ∧ S.J.same (o.ov S.J) v = true ∧
        ∀ i o', i < j → os[i]? = some o' → S.J.same (o'.ov S.J) v = false := by
  unfold wanted; simp only [Bool.false_eq_true, ite_false]; exact firstOnly_iff _ os j

theorem choose_sel (q : Opt V → Bool) (os : List (Opt V)) : (choose q os).map (·.sel) = firstOnly q os := by
  induction os with
  | nil => rfl
  | cons a os ih =>
    unfold choose firstOnly
    split
    · simp only [List.map_cons, List.map_map]; congr 1
    · rw [List.map_cons, ih]; rfl

theorem wanted_ov (S : SelOps V) (m : Bool) (v : V) {l l' : List (Opt V)} (h : l.map (·.ov S.J) = l'.map (·.ov S.J)) :
    wanted S m v l = wanted S m v l' := by
  unfold wanted; split
  · have : ∀ l : List (Opt V), l.map (fun o => S.J.includes v (o.ov S.J)) = (l.map (·.ov S.J)).map (S.J.includes v) := by
      intro l; rw [List.map_map]; rfl
    rw [this l, this l', h]
  · induction l generalizing l' with
    | nil => cases l' with
             | nil => rfl
             | cons _ _ => cases h
    | cons a l ih =>
      cases l' with
      | nil => cases h
      | cons b l' =>
        simp only [List.map_cons, List.cons.injEq] at h
        unfold firstOnly
        rw [h.1, ih h.2]
        have : l.map (fun _ => false) = l'.map (fun _ => false) := by
          rw [List.map_const', List.map_const', show l.length = l'.length by simpa using congrArg List.length h.2]
        rw [this]

theorem selectOptions_core (S : SelOps V) (m : Bool) (v : V) (mt : Bool) (os : List (Opt V)) :
    (selectOptions S m v mt os).1.map Opt.core = os.map Opt.core := by
  unfold selectOptions; repeat' split
  · rfl
  · rfl
  · rw [List.map_map]; exact List.map_congr_left (fun o _ => rfl)
  · exact choose_core _ os
  · rfl

/-- Whether SelectOptions sets the selection for the value `v`: for `multiple` it is an array. -/
def Settable (S : SelOps V) (m : Bool) (v : V) : Prop := m = true → S.isArr v = true ∧ S.J.nullish v = false

/-- **SelectOptions selects the options that match** (sec-selectoptions). -/
theorem selectOptions_sel (S : SelOps V) (m : Bool) (v : V) (mt : Bool) (os : List (Opt V)) (h : Settable S m v)
    (hm : m = false → mt = false ∨ S.isUndef v = false) :
    (selectOptions S m v mt os).1.map (·.sel) = wanted S m v os := by
  unfold selectOptions wanted
  cases m with
  | true =>
    obtain ⟨h1, h2⟩ := h rfl
    simp only [ite_true, h1, h2, Bool.not_true, Bool.false_eq_true, ite_false, List.map_map]; rfl
  | false =>
    have : (os.any (fun o => S.J.same (o.ov S.J) v) || !mt || !S.isUndef v) = true := by
      rcases hm rfl with h | h <;> simp [h]
    simp only [Bool.false_eq_true, ite_false, this, ite_true]
    exact choose_sel _ os

/-- Whether a value of a multiple `select` is neither undefined, null nor an array (bind.select.multiple-invalid). -/
def Invalid (S : SelOps V) (m : Bool) (v : V) : Prop := m = true ∧ S.J.nullish v = false ∧ S.isArr v = false

/-- **SelectOptions warns exactly for an invalid value, and then changes nothing** (bind.select.multiple-invalid). -/
theorem selectOptions_warns (S : SelOps V) (m : Bool) (v : V) (mt : Bool) (os : List (Opt V)) :
    ((selectOptions S m v mt os).2 = true ↔ Invalid S m v) ∧
      (Invalid S m v → (selectOptions S m v mt os).1 = os) := by
  unfold selectOptions Invalid
  cases m <;> cases S.J.nullish v <;> cases S.isArr v <;> simp <;> split <;> simp

/-! ## ReadSelection -/

/-- **ReadSelection of a single `select`** (sec-bindselectvalue step 2, bind.select.change-event, bind.select.form-reset): the
    option value of the first option that matches; if none matches, that of the first option without the `disabled` attribute;
    null if every option has it. -/
theorem readSel_single (J : JsOps V) (arr : List V → V) (q : Opt V → Bool) (os : List (Opt V)) :
    let w := readSel J arr false q os
    (∃ pre o post, os = pre ++ o :: post ∧ q o = true ∧ (∀ x ∈ pre, q x = false) ∧ w = o.ov J) ∨
    ((∀ x ∈ os, q x = false) ∧ ∃ pre o post, os = pre ++ o :: post ∧ o.disabled = false ∧ (∀ x ∈ pre, x.disabled = true) ∧
      w = o.ov J) ∨
    ((∀ x ∈ os, q x = false) ∧ (∀ x ∈ os, x.disabled = true) ∧ w = J.null) := by
  intro w
  show _ ∨ _ ∨ _
  have hw : w = readSel J arr false q os := rfl
  unfold readSel at hw
  simp only [Bool.false_eq_true, ite_false] at hw
  cases h1 : os.find? q with
  | some o =>
    rw [h1] at hw
    obtain ⟨h2, pre, post, h3, h4⟩ := List.find?_eq_some_iff_append.mp h1
    exact .inl ⟨pre, o, post, h3, h2, fun x hx => by simpa using h4 x hx, hw⟩
  | none =>
    rw [h1] at hw
    have hq : ∀ x ∈ os, q x = false := fun x hx => by simpa using List.find?_eq_none.mp h1 x hx
    cases h2 : os.find? (fun o => !o.disabled) with
    | some o =>
      rw [h2] at hw
      obtain ⟨h3, pre, post, h4, h5⟩ := List.find?_eq_some_iff_append.mp h2
      exact .inr (.inl ⟨hq, pre, o, post, h4, by simpa using h3, fun x hx => by simpa using h5 x hx, hw⟩)
    | none =>
      rw [h2] at hw
      exact .inr (.inr ⟨hq, fun x hx => by simpa using List.find?_eq_none.mp h2 x hx, hw⟩)

/-- What a choice in a `select` with `multiple` selects, in tree order (bind.select.multiple). -/
theorem pick_filter (ks : List Nat) (os : List (Opt V)) (J : JsOps V) :
    ((pick true ks os).filter (·.sel)).map (·.ov J) =
      (os.zipIdx.filter (fun x => ks.contains x.2)).map (fun x => x.1.ov J) := by
  have key : ∀ (os : List (Opt V)) (n : Nat),
      ((os.mapIdx (fun j o => ({ o with sel := ks.contains (n + j), dirty := true } : Opt V))).filter (·.sel)).map (·.ov J) =
        ((os.zipIdx n).filter (fun x => ks.contains x.2)).map (fun x => x.1.ov J) := by
    intro os
    induction os with
    | nil => intro n; rfl
    | cons a os ih =>
      intro n
      rw [List.mapIdx_cons, List.zipIdx_cons]
      have h := ih (n + 1)
      have hfun : (fun (j : Nat) (o : Opt V) => ({ o with sel := ks.contains (n + (j + 1)), dirty := true } : Opt V)) =
          (fun j o => { o with sel := ks.contains (n + 1 + j), dirty := true }) := by
        funext j o; rw [show n + (j + 1) = n + 1 + j by omega]
      simp only [Nat.add_zero]
      rw [hfun, List.filter_cons, List.filter_cons]
      cases hc : ks.contains n with
      | false => simp only [Bool.false_eq_true, ite_false]; exact h
      | true => simp only [ite_true, List.map_cons]; rw [h]; rfl
  have := key os 0
  simp only [Nat.zero_add] at this
  unfold pick
  exact this

/-! ## Updates of the options -/

section
variable [DecidableEq V]

/-- An option element fits an option of the template: it has its text, its disabledness and its remembered value, or one that is
    strictly equal to it; without a remembered value it has no `value` attribute. -/
structure Fits (J : JsOps V) (kt : V × OptT V) (o : Opt V) : Prop where
  key : o.key = kt.1
  text : o.text = kt.2.text J
  disabled : o.disabled = kt.2.disabled
  some : ∀ v, kt.2.mem = some v → ∃ w, o.mem = some w ∧ (w = v ∨ J.strictEq v w = true)
  none : kt.2.mem = none → o.mem = none ∧ o.attr = none

/-- The option elements fit the options of the template, one by one. -/
def FitsAll (J : JsOps V) (ts : List (V × OptT V)) (os : List (Opt V)) : Prop :=
  os.length = ts.length ∧ ∀ (j : Nat) kt o, ts[j]? = Option.some kt → os[j]? = Option.some o → Fits J kt o

omit [DecidableEq V] in
theorem attr_none_of_mem {J : JsOps V} {t : OptT V} (h : t.mem = none) : t.attr J = none := by
  unfold OptT.mem at h; unfold OptT.attr
  cases hv : t.value with
  | none => rfl
  | some v => rw [hv] at h; cases h

omit [DecidableEq V] in
theorem fits_mk (J : JsOps V) (k : V) (t : OptT V) : Fits J (k, t) (mkOpt J k t) where
  key := rfl
  text := rfl
  disabled := rfl
  some v h := ⟨v, h, .inl rfl⟩
  none h := ⟨h, attr_none_of_mem h⟩

omit [DecidableEq V] in
theorem fits_upd (J : JsOps V) (k : V) (t : OptT V) (o : Opt V) (hk : o.key = k) (hn : o.mem = none → o.attr = none) :
    Fits J (k, t) (updOpt J t o) := by
  refine ⟨hk, rfl, rfl, fun v h => ?_, fun h => ?_⟩
  · have h : t.mem = some v := h
    unfold updOpt; dsimp only
    cases hm : o.mem with
    | none => simp [h]
    | some w =>
      simp only [h]
      split
      · rename_i h2; exact ⟨w, rfl, .inr h2⟩
      · exact ⟨v, rfl, .inl rfl⟩
  · have h : t.mem = none := h
    unfold updOpt; dsimp only
    cases hm : o.mem with
    | none => simp [h, hn hm]
    | some w => simp [h, attr_none_of_mem h]

omit [DecidableEq V] in
theorem fits_core {J : JsOps V} {kt : V × OptT V} {o o' : Opt V} (h : Fits J kt o)
    (hc : (⟨o'.key, o'.text, o'.disabled, o'.mem, o'.attr⟩ : V × String × Bool × Option V × Option String) =
      ⟨o.key, o.text, o.disabled, o.mem, o.attr⟩) : Fits J kt o' := by
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  exact ⟨by rw [h1]; exact h.key, by rw [h2]; exact h.text, by rw [h3]; exact h.disabled,
    fun v hv => by rw [h4]; exact h.some v hv, fun hv => by rw [h4, h5]; exact h.none hv⟩

/-- What the template gives an option element. -/
def Opt.given (o : Opt V) : V × String × Bool × Option V × Option String := ⟨o.key, o.text, o.disabled, o.mem, o.attr⟩

omit [DecidableEq V] in
theorem fitsAll_given {J : JsOps V} {ts : List (V × OptT V)} {os os' : List (Opt V)} (h : FitsAll J ts os)
    (hg : os'.map Opt.given = os.map Opt.given) : FitsAll J ts os' := by
  refine ⟨by have := congrArg List.length hg; simp at this; rw [this]; exact h.1, fun j kt o' h1 h2 => ?_⟩
  have h3 : (os'.map Opt.given)[j]? = Option.some o'.given := by rw [List.getElem?_map, h2]; rfl
  rw [hg, List.getElem?_map] at h3
  cases h4 : os[j]? with
  | none => rw [h4] at h3; cases h3
  | some o => rw [h4] at h3; exact fits_core (h.2 j kt o h1 h4) (Option.some.inj h3).symm

theorem fits_render (J : JsOps V) (old : List (Opt V)) (ts : List (V × OptT V)) (hn : ∀ o ∈ old, o.mem = none → o.attr = none) :
    FitsAll J ts (renderOpts J old ts) := by
  refine ⟨by simp [renderOpts], fun j kt o h1 h2 => ?_⟩
  unfold renderOpts at h2
  rw [List.getElem?_map, h1] at h2
  simp only [Option.map_some, Option.some.injEq] at h2
  subst h2
  cases hf : old.find? (fun o => o.key = kt.1) with
  | none => exact fits_mk J kt.1 kt.2
  | some x =>
    have h3 : x.key = kt.1 := by simpa using List.find?_some hf
    exact fits_upd J kt.1 kt.2 x h3 (hn x (List.mem_of_find?_eq_some hf))

omit [DecidableEq V] in
theorem fitsAll_noAttr {J : JsOps V} {ts : List (V × OptT V)} {os : List (Opt V)} (h : FitsAll J ts os) :
    ∀ o ∈ os, o.mem = none → o.attr = none := by
  intro o ho hm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
  have hj' : j < ts.length := by rw [← h.1]; exact hj
  have hf := h.2 j _ _ (List.getElem?_eq_getElem hj') (List.getElem?_eq_getElem hj)
  cases hv : (ts[j]).2.mem with
  | none => exact (hf.none hv).2
  | some v => obtain ⟨w, hw, _⟩ := hf.some v hv; rw [hm] at hw; cases hw

/-- The options of a template whose option values depend on the state only through `value` attributes (sec-bind-select: the runtime
    observes those): an option without a `value` attribute has the same option value in every state, for the same key. -/
def Steady (J : JsOps V) (c : SelCtl V) : Prop :=
  ∀ σ σ' k t t', (k, t) ∈ c.opts σ → (k, t') ∈ c.opts σ' → t'.value = none →
    t.value = none ∧ t'.mem = t.mem ∧ (t.mem = none → stripCollapse (t'.text J) = stripCollapse (t.text J))

/-- Each option of the template has a key of its own in each state. -/
def Keyed (c : SelCtl V) : Prop := ∀ σ, ((c.opts σ).map (·.1)).Nodup

/-- An update that moves no option keeps the option element at each position. -/
theorem find_pos {ts : List (V × OptT V)} {os : List (Opt V)} (hm : moved os ts = false) (hk : (ts.map (·.1)).Nodup)
    {j : Nat} {kt : V × OptT V} (hj : ts[j]? = Option.some kt) :
    ∃ o, os[j]? = Option.some o ∧ o.key = kt.1 ∧ os.find? (fun o => o.key = kt.1) = Option.some o := by
  have he : os.map (·.key) = ts.map (·.1) := by unfold moved at hm; simpa using hm
  have h1 : (os.map (·.key))[j]? = Option.some kt.1 := by rw [he, List.getElem?_map, hj]; rfl
  rw [List.getElem?_map] at h1
  cases ho : os[j]? with
  | none => rw [ho] at h1; cases h1
  | some o =>
    rw [ho] at h1
    have h2 : o.key = kt.1 := Option.some.inj h1
    refine ⟨o, rfl, h2, ?_⟩
    have hj' := (List.getElem?_eq_some_iff.mp ho).1
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using h2, j, hj', (List.getElem?_eq_some_iff.mp ho).2, fun i hi => ?_⟩
    have hne : (os[i]'(by omega)).key ≠ o.key := by
      rw [← he] at hk
      have := List.pairwise_iff_getElem.mp hk i j (by simp; omega) (by simpa using hj') hi
      simpa [(List.getElem?_eq_some_iff.mp ho).2] using this
    simpa [← h2] using hne

theorem render_sel (J : JsOps V) {ts : List (V × OptT V)} {os : List (Opt V)} (hm : moved os ts = false)
    (hk : (ts.map (·.1)).Nodup) : (renderOpts J os ts).map (·.sel) = os.map (·.sel) := by
  have hl : os.length = ts.length := by
    have : os.map (·.key) = ts.map (·.1) := by unfold moved at hm; simpa using hm
    simpa using congrArg List.length this
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map]
  unfold renderOpts
  rw [List.getElem?_map]
  cases hj : ts[j]? with
  | none =>
    have : os[j]? = none := by rw [List.getElem?_eq_none_iff] at hj ⊢; omega
    rw [this]; rfl
  | some kt =>
    obtain ⟨o, h1, _, h3⟩ := find_pos hm hk hj
    rw [h1]; simp only [Option.map_some, h3]; rfl

/-- What the runtime reads of an option when it selects, marks and observes options. -/
def Opt.seen (J : JsOps V) (o : Opt V) : V × Option V × V × Bool := (o.key, o.mem, o.ov J, o.dflt)

/-- **An update that the runtime does not observe** (bind.select.options-change): if no option is inserted, removed or moved and no
    `value` attribute changes, in a template whose other option values are the same in every state (`Steady`), the option values,
    the `selected` attributes and the remembered values stay. -/
theorem quiet {J : JsOps V} {c : SelCtl V} (hs : Steady J c) (hk : Keyed c) {σ σ' : Store V} {os : List (Opt V)}
    (hf : FitsAll J (c.opts σ) os) (ht : touched J os (c.opts σ') = false) :
    (renderOpts J os (c.opts σ')).map (Opt.seen J) = os.map (Opt.seen J) := by
  unfold touched at ht
  rw [Bool.or_eq_false_iff] at ht
  obtain ⟨hm, ha⟩ := ht
  have he : os.map (·.key) = (c.opts σ').map (·.1) := by unfold moved at hm; simpa using hm
  have hl : os.length = (c.opts σ').length := by simpa using congrArg List.length he
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map]
  unfold renderOpts
  rw [List.getElem?_map]
  cases hj : (c.opts σ')[j]? with
  | none =>
    have : os[j]? = none := by rw [List.getElem?_eq_none_iff] at hj ⊢; omega
    rw [this]; rfl
  | some kt =>
    obtain ⟨o, h1, h2, h3⟩ := find_pos hm (hk σ') hj
    rw [h1]
    simp only [Option.map_some, h3, Option.some.injEq]
    have hjl : j < (c.opts σ).length := by rw [← hf.1]; exact (List.getElem?_eq_some_iff.mp h1).1
    have h4 := hf.2 j _ _ (List.getElem?_eq_getElem hjl) h1
    have h5 : ((c.opts σ)[j]).1 = kt.1 := by rw [← h4.key, h2]
    have hat : attrTouched J kt.2 o = false := by
      have := List.any_eq_false.mp ha kt (List.mem_of_getElem? hj)
      rw [h3] at this; simpa using this
    have hmem : (updOpt J kt.2 o).mem = o.mem ∧ ((updOpt J kt.2 o).mem = none → (updOpt J kt.2 o).valueProp = o.valueProp) := by
      cases hv : kt.2.value with
      | some v =>
        have hmv : kt.2.mem = some v := by unfold OptT.mem; rw [hv]
        unfold attrTouched at hat; rw [hv] at hat
        cases hw : o.mem with
        | none => rw [hw] at hat; cases hat
        | some w =>
          rw [hw] at hat
          have : J.strictEq v w = true := by simpa using hat
          unfold updOpt; simp [hmv, hw, this]
      | none =>
        obtain ⟨g1, g2, g3⟩ := hs σ σ' kt.1 ((c.opts σ)[j]).2 kt.2 (by rw [← h5]; exact List.getElem_mem hjl)
          (List.mem_of_getElem? hj) hv
        cases hv0 : ((c.opts σ)[j]).2.mem with
        | none =>
          obtain ⟨f1, f2⟩ := h4.none hv0
          have htm : kt.2.mem = none := by rw [g2, hv0]
          refine ⟨by unfold updOpt; simp [htm, f1], fun _ => ?_⟩
          have ha : (updOpt J kt.2 o).attr = none := by unfold updOpt; simp [htm, f1, f2]
          unfold Opt.valueProp
          rw [ha, f2]
          show stripCollapse (kt.2.text J) = stripCollapse o.text
          rw [g3 hv0, h4.text]
        | some v =>
          obtain ⟨w, f1, f2⟩ := h4.some v hv0
          have htm : kt.2.mem = some v := by rw [g2, hv0]
          have : (updOpt J kt.2 o).mem = some w := by
            unfold updOpt; simp only [htm, f1]
            split
            · rfl
            · rename_i hne
              rcases f2 with f2 | f2
              · rw [f2]
              · exact absurd f2 hne
          exact ⟨by rw [this, f1], fun h => by rw [this] at h; cases h⟩
    unfold Opt.seen
    have hov : (updOpt J kt.2 o).ov J = o.ov J := by
      unfold Opt.ov
      cases hw : o.mem with
      | some w => rw [hmem.1, hw]; rfl
      | none => rw [hmem.1, hw, hmem.2 (by rw [hmem.1, hw])]
    rw [hmem.1, hov]
    rfl

/-- Whether an update is observed depends only on the keys and the remembered values. -/
theorem touched_seen (J : JsOps V) {os os' : List (Opt V)} (h : os'.map (Opt.seen J) = os.map (Opt.seen J))
    (ts : List (V × OptT V)) : touched J os' ts = touched J os ts := by
  have hk : os'.map (·.key) = os.map (·.key) := by
    have : ∀ l : List (Opt V), l.map (·.key) = (l.map (Opt.seen J)).map (·.1) := by intro l; rw [List.map_map]; rfl
    rw [this os', this os, h]
  have hf : ∀ k, (os'.find? (fun o => o.key = k)).map (·.mem) = (os.find? (fun o => o.key = k)).map (·.mem) := by
    intro k
    have : ∀ l : List (Opt V), (l.find? (fun o => o.key = k)).map (·.mem) =
        ((l.map (Opt.seen J)).find? (fun x => x.1 = k)).map (·.2.1) := by
      intro l; rw [List.find?_map, Option.map_map]; rfl
    rw [this os', this os, h]
  have hg : ∀ (l : List (Opt V)) (kt : V × OptT V), (match l.find? (fun o => o.key = kt.1) with
      | some o => attrTouched J kt.2 o | none => true) =
      (match (l.find? (fun o => o.key = kt.1)).map (·.mem) with
        | some m => (match kt.2.value, m with | some v, some w => !(J.strictEq v w) | some _, none => true | none, _ => false)
        | none => true) := by
    intro l kt; cases l.find? (fun o => o.key = kt.1) <;> rfl
  unfold touched moved
  rw [hk]
  congr 1
  congr 1
  funext kt
  exact (hg os' kt).trans (by rw [hf]; exact (hg os kt).symm)

end

end SvelteRender.Pkg11Bindings06
