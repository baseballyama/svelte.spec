/-
  Annex D (SvelteStdlib, area "full"): the theorems on `SvelteURL` and `SvelteURLSearchParams`
  (sec-svelteurl, sec-svelteurlsearchparams).
-/
import SvelteStdlib.FullURL

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullURL

variable {U : Type}

/-! ### The list operations -/

theorem pSetAux_id (n v : String) (L : PList) (b : Bool) (h : ∀ p ∈ L, p.1 ≠ n) :
    pSetAux n v L b = L := by
  induction L generalizing b with
  | nil => rfl
  | cons p l ih =>
    have hp : p.1 ≠ n := h p (List.mem_cons_self ..)
    have hl : ∀ q ∈ l, q.1 ≠ n := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp [pSetAux, hp, ih _ hl]

theorem getAll_nil_of (L : PList) (n : String) (h : ∀ p ∈ L, p.1 ≠ n) : pGetAll L n = [] := by
  simp only [pGetAll, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
  exact fun p hp => h p hp

theorem getAll_pSetAux_true (n v : String) (L : PList) : pGetAll (pSetAux n v L true) n = [] := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    by_cases hp : p.1 = n
    · simp [pSetAux, hp, ih]
    · simp only [pSetAux, hp, ite_false]
      simp only [pGetAll, List.filter_cons, beq_iff_eq, hp, ite_false] at ih ⊢
      exact ih

theorem getAll_pSetAux_false (n v : String) (L : PList) (h : L.any (fun p => p.1 == n) = true) :
    pGetAll (pSetAux n v L false) n = [v] := by
  induction L with
  | nil => simp at h
  | cons p l ih =>
    by_cases hp : p.1 = n
    · simp only [pSetAux, hp, ite_true, Bool.false_eq_true, ite_false]
      have := getAll_pSetAux_true n v l
      simp only [pGetAll, List.filter_cons, beq_self_eq_true, ite_true, List.map_cons] at this ⊢
      rw [this]
    · have h' : l.any (fun p => p.1 == n) = true := by
        simpa [List.any_cons, hp] using h
      simp only [pSetAux, hp, ite_false]
      have := ih h'
      simp only [pGetAll, List.filter_cons, beq_iff_eq, hp, ite_false] at this ⊢
      exact this

/-- After `set(name, value)`, `getAll(name)` is « value » (URL Standard). -/
theorem getAll_pSet (L : PList) (n v : String) : pGetAll (pSet L n v) n = [v] := by
  unfold pSet
  split
  · rename_i h; exact getAll_pSetAux_false n v L h
  · rename_i h
    have hn : ∀ p ∈ L, p.1 ≠ n := by
      intro p hp he
      apply h
      simp only [List.any_eq_true, beq_iff_eq]; exact ⟨p, hp, he⟩
    have h0 := getAll_nil_of L n hn
    simp only [pGetAll, List.filter_append, List.map_append] at h0 ⊢
    rw [h0]; simp

/-- `set(name, value)` does not change a list whose values of name are already « value ». -/
theorem pSet_id (L : PList) (n v : String) (h : pGetAll L n = [v]) : pSet L n v = L := by
  have hany : L.any (fun p => p.1 == n) = true := by
    cases hL : L.any (fun p => p.1 == n) with
    | true => rfl
    | false =>
      exfalso
      have : ∀ p ∈ L, p.1 ≠ n := by
        intro p hp he
        have := List.any_eq_false.mp hL p hp
        simp [he] at this
      rw [getAll_nil_of L n this] at h; cases h
  simp only [pSet, hany, ite_true]
  clear hany
  induction L with
  | nil => simp [pGetAll] at h
  | cons p l ih =>
    by_cases hp : p.1 = n
    · simp only [pGetAll, List.filter_cons, hp, beq_self_eq_true, ite_true, List.map_cons,
        List.cons.injEq] at h
      have hl : ∀ q ∈ l, q.1 ≠ n := by
        intro q hq he
        have h2 := h.2
        simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq] at h2
        exact h2 q hq he
      simp only [pSetAux, hp, ite_true, Bool.false_eq_true, ite_false, pSetAux_id n v l true hl]
      obtain ⟨a, b⟩ := p
      simp only at hp h
      subst hp; rw [h.1]
    · simp only [pGetAll, List.filter_cons, beq_iff_eq, hp, ite_false] at h
      simp only [pSetAux, hp, ite_false, ih h]

/-- `delete(name [, value])` does not change a list that has no matching pair. -/
theorem pDelete_id (L : PList) (n : String) (ov : Option String) (h : pHas L n ov = false) :
    pDelete L n ov = L := by
  unfold pDelete
  apply List.filter_eq_self.mpr
  intro p hp
  have := List.any_eq_false.mp h p hp
  simp [this]

/-! ### Versions -/

theorem cset_val (c : Cell String) (v : String) : (cset c v).val = v := by
  unfold cset; split <;> simp_all

theorem cset_ver (c : Cell String) (v : String) :
    (cset c v).ver = if c.val = v then c.ver else c.ver + 1 := by
  unfold cset; split <;> simp_all

theorem Le.refl (σ : St U) : Le σ σ :=
  ⟨fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩, Nat.le_refl _, fun _ => rfl⟩

theorem Le.trans {σ1 σ2 σ3 : St U} (a : Le σ1 σ2) (b : Le σ2 σ3) : Le σ1 σ3 := by
  refine ⟨fun c => ?_, ?_, ?_⟩
  · have ha := a.1 c; have hb := b.1 c
    refine ⟨Nat.le_trans ha.1 hb.1, fun he => ?_⟩
    have e1 : (σ1.cs c).ver = (σ2.cs c).ver := Nat.le_antisymm ha.1 (he ▸ hb.1)
    have e2 : (σ2.cs c).ver = (σ3.cs c).ver := by omega
    exact (ha.2 e1).trans (hb.2 e2)
  · exact Nat.le_trans a.2.1 b.2.1
  · intro he
    have e1 : σ1.pv.ver = σ2.pv.ver := Nat.le_antisymm a.2.1 (he ▸ b.2.1)
    have e2 : σ2.pv.ver = σ3.pv.ver := by omega
    exact (a.2.2 e1).trans (b.2.2 e2)

variable (O : Oracle U)

theorem replaceParams_cs (σ : St U) (L : PList) : (replaceParams O σ L).cs = σ.cs := by
  unfold replaceParams; split
  · rfl
  · split <;> rfl

theorem replaceParams_url (σ : St U) (L : PList) : (replaceParams O σ L).url = σ.url := by
  unfold replaceParams; split
  · rfl
  · split <;> rfl

theorem replaceParams_flags (σ : St U) (L : PList) :
    (replaceParams O σ L).linked = σ.linked ∧ (replaceParams O σ L).updating = σ.updating := by
  unfold replaceParams; split
  · simp
  · split <;> simp

theorem replaceParams_updating (σ : St U) (L : PList) (h : σ.updating = true) :
    replaceParams O σ L = σ := by simp [replaceParams, h]

theorem syncComps_le (σ : St U) (u' : U) (as : List Comp) (c : Comp) :
    (σ.cs c).ver ≤ (syncComps O σ u' as c).ver ∧
      ((σ.cs c).ver = (syncComps O σ u' as c).ver → (σ.cs c).val = (syncComps O σ u' as c).val) := by
  unfold syncComps
  split
  · rw [cset_ver, cset_val]; split
    · rename_i h; exact ⟨Nat.le_refl _, fun _ => h⟩
    · exact ⟨Nat.le_succ _, fun h => by omega⟩
  · exact ⟨Nat.le_refl _, fun _ => rfl⟩

theorem urlSet_le (σ : St U) (s : Setter) (v : String) : Le σ (urlSet O σ s v) := by
  unfold urlSet
  simp only
  split
  · refine ⟨fun c => ?_, ?_⟩
    · rw [replaceParams_cs]; exact syncComps_le O σ _ _ c
    · unfold replaceParams; split
      · exact ⟨Nat.le_refl _, fun _ => rfl⟩
      · split
        · exact ⟨Nat.le_refl _, fun _ => rfl⟩
        · simp only [cincr]; exact ⟨Nat.le_succ _, fun h => by omega⟩
  · exact ⟨fun c => syncComps_le O σ _ _ c, Nat.le_refl _, fun _ => rfl⟩

/-- UpdateURL changes neither [[VersionSource]] nor the list. -/
theorem updateURL_pv_list (σ : St U) : (updateURL O σ).pv = σ.pv ∧ (updateURL O σ).list = σ.list := by
  unfold updateURL
  split
  · exact ⟨rfl, rfl⟩
  · simp only [urlSet]
    split
    · rw [replaceParams_updating O _ _ rfl]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem updateURL_le (σ : St U) : Le σ (updateURL O σ) := by
  have hp := updateURL_pv_list O σ
  refine ⟨fun c => ?_, by rw [hp.1]; exact Nat.le_refl _, fun _ => hp.2.symm⟩
  unfold updateURL; split
  · exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · dsimp only
    exact (urlSet_le O { σ with updating := true } (.comp .search) (searchStr (O.ser σ.list))).1 c

theorem bump_le (σ0 σ1 : St U) (hc : σ1.cs = σ0.cs) (hv : σ1.pv = σ0.pv) :
    Le σ0 (bump O σ1) := by
  have hu := updateURL_le O σ1
  have hp := updateURL_pv_list O σ1
  refine ⟨fun c => by rw [← hc]; exact hu.1 c, ?_, ?_⟩
  · simp only [bump, cincr, hp.1, hv]; omega
  · simp only [bump, cincr, hp.1, hv]; omega

theorem pStep_le (σ : St U) (p : POp) : Le σ (pStep O σ p) := by
  cases p with
  | append n v => exact bump_le O σ _ rfl rfl
  | delete n ov =>
    simp only [pStep]
    split
    · exact bump_le O σ _ rfl rfl
    · rename_i h
      rw [pDelete_id _ _ _ (by simpa using h)]
      exact Le.refl σ
  | set n v =>
    simp only [pStep]
    split
    · exact bump_le O σ _ rfl rfl
    · rename_i h
      have h' : pGetAll σ.list n = [v] := by
        have := getAll_pSet σ.list n v; rw [Classical.not_not.mp h, this]
      rw [pSet_id _ _ _ h']
      exact Le.refl σ
  | sort => exact bump_le O σ _ rfl rfl

theorem step_le (σ : St U) (o : Op) : Le σ (step O σ o) := by
  cases o with
  | url s v => exact urlSet_le O σ s v
  | params p => exact pStep_le O σ p

theorem run_le (σ : St U) (os : List Op) : Le σ (run O σ os) := by
  induction os generalizing σ with
  | nil => exact Le.refl σ
  | cons o os ih => exact Le.trans (step_le O σ o) (ih _)

/-! ### The invariant `Sync` -/

theorem syncComps_val (σ : St U) (u' : U) (as : List Comp) (c : Comp) (hc : c ∈ as) :
    (syncComps O σ u' as c).val = O.get u' c := by simp [syncComps, hc, cset_val]

theorem syncComps_out (σ : St U) (u' : U) (as : List Comp) (c : Comp) (hc : c ∉ as) :
    syncComps O σ u' as c = σ.cs c := by simp [syncComps, hc]

theorem search_not_affected (s : Setter) (h1 : s ≠ .href) (h2 : s ≠ .comp .search) :
    Comp.search ∉ affected s := by
  cases s with
  | comp c => cases c <;> simp_all [affected]
  | host => simp [affected]
  | href => exact absurd rfl h1

/-- A setter preserves the invariant (sec-svelteurl-setters). -/
theorem urlSet_sync (hl : Laws O) (σ : St U) (hs : Sync O σ) (s : Setter) (v : String) :
    Sync O (urlSet O σ s v) := by
  have hcomps : ∀ c, (syncComps O σ (O.set σ.url s v) (affected s) c).val = O.get (O.set σ.url s v) c := by
    intro c
    by_cases hc : c ∈ affected s
    · exact syncComps_val O σ _ _ c hc
    · rw [syncComps_out O σ _ _ c hc, hs.comps c, hl.frame _ _ _ c hc]
  unfold urlSet; dsimp only
  split
  · refine ⟨?_, ?_, ?_⟩
    · rw [(replaceParams_flags O _ _).2]; exact hs.upd
    · intro c; rw [replaceParams_cs, replaceParams_url]; exact hcomps c
    · intro hlk
      rw [replaceParams_url]
      unfold replaceParams
      simp only [hs.upd, Bool.false_eq_true, ite_false]
      split
      · rename_i he; exact (hl.serInj _ _ he).symm
      · rfl
  · rename_i hsh
    refine ⟨hs.upd, hcomps, ?_⟩
    intro hlk
    have hn := search_not_affected s (fun h => hsh (Or.inl h)) (fun h => hsh (Or.inr h))
    simp only [Oracle.params]; rw [hl.frame _ _ _ _ hn]; exact hs.params hlk

/-- UpdateURL of a linked `searchParams` (sec-svelteurlsearchparams-updateurl): the `search`
    setter with "?" and the serialization, whose ReplaceParams returns at its step 1. -/
theorem updateURL_linked (σ : St U) (hlk : σ.linked = true) (hu : σ.updating = false) :
    updateURL O σ = { σ with url := O.set σ.url (.comp .search) (searchStr (O.ser σ.list)),
                             cs := syncComps O σ (O.set σ.url (.comp .search) (searchStr (O.ser σ.list))) [.search] } := by
  simp [updateURL, hlk, hu, urlSet, affected, replaceParams]; rfl

theorem updateURL_unlinked (σ : St U) (hlk : σ.linked = false) : updateURL O σ = σ := by
  simp [updateURL, hlk]

theorem bump_sync (hl : Laws O) (σ : St U) (hu : σ.updating = false)
    (hc : ∀ c, (σ.cs c).val = O.get σ.url c) : Sync O (bump O σ) := by
  cases hlk : σ.linked with
  | false =>
    simp only [bump, updateURL_unlinked O σ hlk]
    exact ⟨hu, hc, fun h => by simp [hlk] at h⟩
  | true =>
    simp only [bump, updateURL_linked O σ hlk hu]
    refine ⟨hu, fun c => ?_, fun _ => (hl.round _ _).symm⟩
    by_cases hcs : c = .search
    · subst hcs; dsimp only; exact syncComps_val O σ _ _ _ (by simp)
    · dsimp only
      rw [syncComps_out O σ _ _ c (by simp [hcs]), hc c]
      exact (hl.frame _ _ _ c (by simp [affected, hcs])).symm

theorem pStep_sync (hl : Laws O) (σ : St U) (hs : Sync O σ) (p : POp) : Sync O (pStep O σ p) := by
  cases p with
  | append n v => exact bump_sync O hl _ hs.upd hs.comps
  | delete n ov =>
    simp only [pStep]
    split
    · exact bump_sync O hl _ hs.upd hs.comps
    · rename_i h
      rw [pDelete_id _ _ _ (by simpa using h)]; exact hs
  | set n v =>
    simp only [pStep]
    split
    · exact bump_sync O hl _ hs.upd hs.comps
    · rename_i h
      have h' : pGetAll σ.list n = [v] := by
        have := getAll_pSet σ.list n v; rw [Classical.not_not.mp h, this]
      rw [pSet_id _ _ _ h']; exact hs
  | sort => exact bump_sync O hl _ hs.upd hs.comps

/-- The invariant holds after any operations: the component sources hold the built-in getters,
    and the list of `searchParams` is the list of the URL's query (sec-svelteurl,
    sec-svelteurlsearchparams-updateurl, sec-svelteurlsearchparams-replace). -/
theorem sync_run (hl : Laws O) (σ : St U) (hs : Sync O σ) (os : List Op) : Sync O (run O σ os) := by
  induction os generalizing σ with
  | nil => exact hs
  | cons o os ih =>
    apply ih
    cases o with
    | url s v => exact urlSet_sync O hl σ hs s v
    | params p => exact pStep_sync O hl σ hs p

/-- A new `SvelteURL` satisfies the invariant (sec-svelteurl-constructor). -/
theorem create_sync (u : U) : Sync O (create O u) := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-! ### Reads -/

theorem not_notified_ver {σ σ' : St U} {r : Read} (hn : ¬ Notified σ' (deps σ r)) (s : Src)
    (hs : s ∈ srcs r) : ver σ' s = ver σ s := by
  apply Classical.byContradiction
  intro hne
  exact hn ⟨(s, ver σ s), List.mem_map.mpr ⟨s, hs, rfl⟩, hne⟩

/-- lib.reactivity.url.component and lib.reactivity.params.read, for all histories: a reaction
    that read a component getter or `searchParams` and is not notified after any setters and
    writing methods reads the same result again (no lost change). With the invariant, that result
    is what the built-in `URL` returns (lib.reactivity.builtins.subclass). -/
theorem no_lost_change (σ : St U) (os : List Op) (r : Read) (hr : r = .params ∨ ∃ c, r = .comp c)
    (hn : ¬ Notified (run O σ os) (deps σ r)) : result O (run O σ os) r = result O σ r := by
  have hle := run_le O σ os
  rcases hr with hr | ⟨c, hr⟩ <;> subst hr
  · have := not_notified_ver hn .params (by simp [srcs])
    simp only [ver] at this
    simp only [result, hle.2.2 this.symm]
  · have := not_notified_ver hn (.comp c) (by simp [srcs])
    simp only [ver] at this
    simp only [result, (hle.1 c).2 this.symm]

/-- With the invariant, a component getter returns the built-in getter, and a linked
    `searchParams` the list of the built-in `searchParams` (lib.reactivity.builtins.subclass). -/
theorem result_builtin (σ : St U) (hs : Sync O σ) (r : Read) (hlk : σ.linked = true) :
    result O σ r = builtin O σ r := by
  cases r <;> simp [result, builtin, hs.comps, hs.params hlk]

/-- The built-in getters `host`, `origin` and `href` as strings. -/
def urlRes (u : U) : Read → String
  | .comp c => O.get u c
  | .host => O.host u
  | .origin => O.origin u
  | .href => O.href u
  | .params => O.ser (O.params u)

/-- The built-in getter of a read is determined by the components that the read reads with Get
    (the table of sec-svelteurl-getters). This holds for `host` (URL Standard: the host followed by
    ":" and the port if the port is not empty), and it does not hold for `href` and `origin`
    (`href_stale`, `origin_stale`). -/
def Determined (r : Read) : Prop :=
  ∀ u u', (∀ c, Src.comp c ∈ srcs r → O.get u c = O.get u' c) → urlRes O u r = urlRes O u' r

/-- lib.reactivity.url.composite, for all histories, for the reads whose built-in getter is
    determined by the components they read: a reaction that is not notified reads the same
    result again. -/
theorem composite_no_lost_change (hl : Laws O) (σ : St U) (hs : Sync O σ) (os : List Op) (r : Read)
    (hd : Determined O r) (hn : ¬ Notified (run O σ os) (deps σ r)) :
    urlRes O (run O σ os).url r = urlRes O σ.url r := by
  have hle := run_le O σ os
  have hs' := sync_run O hl σ hs os
  apply hd
  intro c hc
  have := not_notified_ver hn (.comp c) hc
  simp only [ver] at this
  rw [← hs'.comps c, ← hs.comps c, (hle.1 c).2 this.symm]

/-! ### Requirements, write by write -/

/-- lib.reactivity.url.component (second half): a setter does not write the component source of a
    component it does not affect, so a reaction that read only that component is not notified. -/
theorem component_isolated (σ : St U) (s : Setter) (v : String) (c : Comp) (hc : c ∉ affected s) :
    (urlSet O σ s v).cs c = σ.cs c := by
  unfold urlSet; dsimp only
  split
  · rw [replaceParams_cs]; exact syncComps_out O σ _ _ c hc
  · exact syncComps_out O σ _ _ c hc

/-- lib.reactivity.url.component (first half), lib.reactivity.url.protocol-port and
    lib.reactivity.url.set-same: a setter changes the version of the source of an affected
    component exactly when the built-in getter of that component changed (with the invariant,
    the source held the old getter). -/
theorem component_notified (σ : St U) (hs : Sync O σ) (s : Setter) (v : String) (c : Comp)
    (hc : c ∈ affected s) :
    ((urlSet O σ s v).cs c).ver ≠ (σ.cs c).ver ↔ O.get (O.set σ.url s v) c ≠ O.get σ.url c := by
  have : (urlSet O σ s v).cs c = cset (σ.cs c) (O.get (O.set σ.url s v) c) := by
    unfold urlSet; dsimp only
    split
    · rw [replaceParams_cs]; simp [syncComps, hc]
    · simp [syncComps, hc]
  rw [this, cset_ver, hs.comps c]
  split
  · rename_i h; simp [h]
  · rename_i h; simp only [ne_eq, Nat.succ_ne_self, not_false_eq_true, true_iff]; exact fun e => h e.symm

/-- lib.reactivity.url.protocol-port: the `protocol` setter writes the port source, so a reaction
    that read `port` is notified when the built-in setter cleared the port. -/
theorem protocol_port (σ : St U) (hs : Sync O σ) (v : String)
    (h : O.get (O.set σ.url (.comp .protocol) v) .port ≠ O.get σ.url .port) :
    ((urlSet O σ (.comp .protocol) v).cs .port).ver ≠ (σ.cs .port).ver :=
  (component_notified O σ hs (.comp .protocol) v .port (by simp [affected])).mpr h

/-- lib.reactivity.url.url-to-params: the `search` and `href` setters replace the list of
    `searchParams` with the list of the new query, and change [[VersionSource]] exactly when the
    serialization of the list changed. -/
theorem url_to_params (hl : Laws O) (σ : St U) (hs : Sync O σ) (s : Setter) (v : String)
    (hsh : s = .href ∨ s = .comp .search) :
    (urlSet O σ s v).list = O.params (O.set σ.url s v) ∧
      ((urlSet O σ s v).pv.ver ≠ σ.pv.ver ↔ O.ser (O.params (O.set σ.url s v)) ≠ O.ser σ.list) := by
  simp only [urlSet, hsh, ite_true, replaceParams, hs.upd, Bool.false_eq_true, ite_false]
  split
  · rename_i he; exact ⟨(hl.serInj _ _ he).symm, by simp [he]⟩
  · rename_i he; simp [cincr, he]

theorem bump_cases (σ : St U) (hu : σ.updating = false) :
    (bump O σ).linked = σ.linked ∧
      ((bump O σ).cs .search = σ.cs .search ∨ ∃ x, (bump O σ).cs .search = cset (σ.cs .search) x) := by
  cases hlk : σ.linked with
  | false => simp [bump, updateURL_unlinked O σ hlk, hlk]
  | true =>
    simp only [bump, updateURL_linked O σ hlk hu, hlk, true_and]
    exact Or.inr ⟨_, by simp [syncComps]; rfl⟩

theorem pStep_cases (σ : St U) (hu : σ.updating = false) (p : POp) :
    (pStep O σ p).linked = σ.linked ∧
      ((pStep O σ p).cs .search = σ.cs .search ∨ ∃ x, (pStep O σ p).cs .search = cset (σ.cs .search) x) := by
  cases p with
  | append n v => exact bump_cases O _ hu
  | delete n ov =>
    simp only [pStep]; split
    · exact bump_cases O _ hu
    · exact ⟨rfl, Or.inl rfl⟩
  | set n v =>
    simp only [pStep]; split
    · exact bump_cases O _ hu
    · exact ⟨rfl, Or.inl rfl⟩
  | sort => exact bump_cases O _ hu

/-- lib.reactivity.url.params-to-url: after a writing method of `searchParams`, the query of the
    URL parses to the list, and a reaction that read `search` (or `href`, which reads the `search`
    source) is notified exactly when the `search` getter changed. -/
theorem params_to_url (hl : Laws O) (σ : St U) (hs : Sync O σ) (hlk : σ.linked = true) (p : POp) :
    O.params (pStep O σ p).url = (pStep O σ p).list ∧
      (((pStep O σ p).cs .search).ver ≠ (σ.cs .search).ver ↔
        O.get (pStep O σ p).url .search ≠ O.get σ.url .search) := by
  have hs' := pStep_sync O hl σ hs p
  have hc := pStep_cases O σ hs.upd p
  refine ⟨(hs'.params (by rw [hc.1]; exact hlk)).symm, ?_⟩
  rw [← hs'.comps .search, ← hs.comps .search]
  rcases hc.2 with h | ⟨x, h⟩
  · rw [h]; simp
  · rw [h, cset_ver, cset_val]
    split
    · rename_i e; simp [e]
    · rename_i e; simp only [ne_eq, Nat.succ_ne_self, not_false_eq_true, true_iff]; exact fun e' => e e'.symm

/-- lib.reactivity.params.no-change: `set(name, value)` when the values of name are already
    « value », and `delete` when no pair matches, change nothing. -/
theorem params_no_change (σ : St U) (n v : String) (ov : Option String) :
    (pGetAll σ.list n = [v] → pStep O σ (.set n v) = σ) ∧
      (pHas σ.list n ov = false → pStep O σ (.delete n ov) = σ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [pStep, pSet_id _ _ _ h, h, ne_eq, not_true_eq_false, ite_false]
  · simp only [pStep, h, Bool.false_eq_true, ite_false, pDelete_id _ _ _ h]

/-- lib.reactivity.params.set-collapse and lib.reactivity.params.read: `set(name, value)` changes
    [[VersionSource]] when it changes the list of values of name. -/
theorem set_collapse (σ : St U) (n v : String) (h : pGetAll σ.list n ≠ [v]) :
    (pStep O σ (.set n v)).pv.ver = σ.pv.ver + 1 := by
  have h' : pGetAll σ.list n ≠ pGetAll (pSet σ.list n v) n := by rw [getAll_pSet]; exact h
  simp only [pStep, ne_eq, h', not_false_eq_true, ite_true, bump, cincr,
    (updateURL_pv_list O _).1]

/-! ### The composite getters that are not determined by what they read -/

/-- The host's `URL` on the two URLs `http://a/` (false) and `http://a/?` (true), as the URL
    Standard defines them: the `search` getter returns the empty string both for a null query and
    for an empty query, while `href` differs; the `search` setter with "?" gives an empty query.
    Only these two URLs are represented. -/
def emptyQueryOracle : Oracle Bool where
  get _ c := match c with
    | .protocol => "http:" | .hostname => "a" | .pathname => "/" | _ => ""
  set u s v := if s = .comp .search then v != "" else u
  host _ := "a"
  origin _ := "http://a"
  href u := if u then "http://a/?" else "http://a/"
  parseQ _ := []
  ser _ := ""
  sortL L := L

/-- `href` is not determined by the eight components (sec-svelteurl-getters): with
    `url = new SvelteURL('http://a/')`, a reaction that read `url.href` is not notified by
    `url.search = '?'`, although `href` changed from `http://a/` to `http://a/?`. -/
theorem href_stale :
    ¬ Notified (run emptyQueryOracle (create emptyQueryOracle false) [.url (.comp .search) "?"])
        (deps (create emptyQueryOracle false) .href) ∧
      urlRes emptyQueryOracle (run emptyQueryOracle (create emptyQueryOracle false) [.url (.comp .search) "?"]).url .href ≠
        urlRes emptyQueryOracle (create emptyQueryOracle false).url .href := by
  decide

/-- The same gap through UpdateURL (sec-svelteurlsearchparams-updateurl), that is through
    lib.reactivity.url.params-to-url itself: with `url = new SvelteURL('http://a/?')` (an empty
    query, `search` is ""), `url.searchParams.sort()` sets `search` to "" (step 4 of UpdateURL),
    which makes the query null: `href` changes from `http://a/?` to `http://a/`, no component
    getter changes, and a reaction that read `url.href` is not notified. -/
theorem href_stale_sort :
    ¬ Notified (run emptyQueryOracle (create emptyQueryOracle true) [.params .sort])
        (deps (create emptyQueryOracle true) .href) ∧
      urlRes emptyQueryOracle (run emptyQueryOracle (create emptyQueryOracle true) [.params .sort]).url .href ≠
        urlRes emptyQueryOracle (create emptyQueryOracle true).url .href := by
  decide

/-- The host's `URL` on the two URLs `blob:https://a.com/x` (false) and `blob:https://b.com/x`
    (true), as the URL Standard defines them: the origin of a `blob:` URL is the origin of the URL
    in its path, so it changes while protocol, hostname and port do not. -/
def blobOracle : Oracle Bool where
  get u c := match c with
    | .protocol => "blob:" | .pathname => if u then "https://b.com/x" else "https://a.com/x" | _ => ""
  set u s v := if s = .href then v == "blob:https://b.com/x" else u
  host _ := ""
  origin u := if u then "https://b.com" else "https://a.com"
  href u := if u then "blob:https://b.com/x" else "blob:https://a.com/x"
  parseQ _ := []
  ser _ := ""
  sortL L := L

/-- `origin` is not determined by the protocol, the hostname and the port
    (sec-svelteurl-getters): with `url = new SvelteURL('blob:https://a.com/x')`, a reaction that
    read `url.origin` is not notified by `url.href = 'blob:https://b.com/x'`, although `origin`
    changed from `https://a.com` to `https://b.com`. -/
theorem origin_stale :
    ¬ Notified (run blobOracle (create blobOracle false) [.url .href "blob:https://b.com/x"])
        (deps (create blobOracle false) .origin) ∧
      urlRes blobOracle (run blobOracle (create blobOracle false) [.url .href "blob:https://b.com/x"]).url .origin ≠
        urlRes blobOracle (create blobOracle false).url .origin := by
  decide

end FullURL
end SvelteStdlib
