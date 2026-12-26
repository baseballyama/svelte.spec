/-
  Annex D.6 (SvelteRender), package 15-components-07: the context maps (sec-getcontextmap) when the
  current component context can become any earlier context again, as reactions do. The invariant `Maps`
  speaks about every context record, not only about the current one: the map that GetContextMap gives for a
  context holds the entries that the context and its ancestors have set, provided that no ancestor of it
  has set an entry after its descendant has first called a context function (`Settled`; otherwise the
  result is implementation-defined, sec-context-requirements). In particular an entry that an ancestor sets
  after the creation of its descendant, but before the first call of the descendant, is visible to it.
-/
import SvelteRender.Pkg15Components07

namespace SvelteRender.Pkg15Components07

open SvelteRender.Comp (CMap cset cget)
open SvelteRender.Pkg15Components06

/-- For `i` and each of its ancestors that has called a context function, so that its map exists: no
    ancestor of it has set a context entry after its first call. `born` is the number of entries that had
    been set at this call (`touch`). -/
def Settled (x : Ctx) (born : List Nat) (i : Nat) : Prop :=
  ∀ a ∈ chain x.recs i, (x.recs[a]?).any (·.map.isSome) = true → ∀ b ∈ (chain x.recs a).tail, ∀ e ∈ x.sets.drop (born.getD a 0), e.1 ≠ b

/-- What holds of the context records in every state (sec-getcontextmap). -/
structure Maps (x : Ctx) (born : List Nat) : Prop where
  wf : Pkg15Components06.WF x.recs
  old : ∀ e ∈ x.sets, e.1 < x.recs.length
  given : ∀ (i : Nat) (r : Rec), x.recs[i]? = some r → r.given ≠ none → r.map ≠ none
  own : ∀ (i : Nat) (r : Rec), x.recs[i]? = some r → r.map = none → ∀ e ∈ x.sets, e.1 ≠ i
  len : born.length = x.recs.length
  le : ∀ b ∈ born, b ≤ x.sets.length
  ok : ∀ i, i < x.recs.length → Settled x born i → mapOf x.recs i = mapSets (x.visible i) []

theorem maps_init : Maps ⟨[], none, [], []⟩ [] := by constructor <;> simp [Pkg15Components06.WF]

/-- GetContextMap in one step (sec-getcontextmap step 3): the map of the context, or that of its parent. -/
theorem mapOf_eq {recs : List Rec} (hw : Pkg15Components06.WF recs) {c : Nat} {r : Rec} (h : recs[c]? = some r) :
    mapOf recs c = match r.map, r.parent with
      | some m, _ => m
      | none, some p => mapOf recs p
      | none, none => [] := by
  simp only [mapOf, nearF, h]
  cases r.map with
  | some m => rfl
  | none =>
    cases hp : r.parent with
    | none => cases c <;> rfl
    | some p =>
      have := hw c r h p hp
      show nearF recs c (some p) = nearF recs (p + 1) (some p)
      exact nearF_congr hw _ _ p (by omega) (by omega) fun _ _ => rfl

theorem mapOf_out {recs : List Rec} {c : Nat} (h : recs[c]? = none) : mapOf recs c = [] := by
  simp [mapOf, nearF, h]

/-- The first use of a context creates its map (sec-getcontextmap step 3.c), and changes the map that
    GetContextMap gives for no context. -/
theorem mapOf_touch {recs : List Rec} (hw : Pkg15Components06.WF recs) (c : Nat) : ∀ n i, i ≤ n →
    mapOf (setMap recs c (mapOf recs c)) i = mapOf recs i := by
  have hw' : Pkg15Components06.WF (setMap recs c (mapOf recs c)) := wf_congr hw fun i => setMap_gp _ _ _ _
  intro n
  induction n with
  | zero =>
    intro i hi
    cases h : recs[i]? with
    | none => rw [mapOf_out h, mapOf_out]; rw [setMap_get]; split <;> simp [h]
    | some r =>
      by_cases e : c = i
      · subst e; simp [mapOf, nearF, setMap_get, h]
      · have h' : (setMap recs c (mapOf recs c))[i]? = some r := by rw [setMap_get, ite_eq_right e, h]
        rw [mapOf_eq hw h, mapOf_eq hw' h']
        cases r.map with
        | some _ => rfl
        | none =>
          cases hp : r.parent with
          | none => rfl
          | some p => have := hw i r h p hp; omega
  | succ n ih =>
    intro i hi
    cases h : recs[i]? with
    | none => rw [mapOf_out h, mapOf_out]; rw [setMap_get]; split <;> simp [h]
    | some r =>
      by_cases e : c = i
      · subst e; simp [mapOf, nearF, setMap_get, h]
      · have h' : (setMap recs c (mapOf recs c))[i]? = some r := by rw [setMap_get, ite_eq_right e, h]
        rw [mapOf_eq hw h, mapOf_eq hw' h']
        cases r.map with
        | some _ => rfl
        | none =>
          cases hp : r.parent with
          | none => rfl
          | some p => have := hw i r h p hp; exact ih p (by omega)

/-- `setContext` in the context `c` changes the map of `c` and of contexts below it only. -/
theorem mapOf_other {x : Ctx} (hw : Pkg15Components06.WF x.recs)
    (hg : ∀ (i : Nat) (r : Rec), x.recs[i]? = some r → r.given ≠ none → r.map ≠ none) (c : Nat)
    (m : CMap Val Val) : ∀ n i, i ≤ n → c ∉ chain x.recs i → mapOf (setMap x.recs c m) i = mapOf x.recs i := by
  have hw' : Pkg15Components06.WF (setMap x.recs c m) := wf_congr hw fun i => setMap_gp _ _ _ _
  intro n
  induction n with
  | zero =>
    intro i hi hc
    cases h : x.recs[i]? with
    | none => rw [mapOf_out h, mapOf_out]; rw [setMap_get]; split <;> simp [h]
    | some r =>
      have e : c ≠ i := by rintro rfl; apply hc; rw [chain_eq hw h]; simp
      have h' : (setMap x.recs c m)[i]? = some r := by rw [setMap_get, ite_eq_right e, h]
      rw [mapOf_eq hw h, mapOf_eq hw' h']
      cases hm : r.map with
      | some _ => rfl
      | none =>
        cases hp : r.parent with
        | none => rfl
        | some p => have := hw i r h p hp; omega
  | succ n ih =>
    intro i hi hc
    cases h : x.recs[i]? with
    | none => rw [mapOf_out h, mapOf_out]; rw [setMap_get]; split <;> simp [h]
    | some r =>
      have e : c ≠ i := by rintro rfl; apply hc; rw [chain_eq hw h]; simp
      have h' : (setMap x.recs c m)[i]? = some r := by rw [setMap_get, ite_eq_right e, h]
      rw [mapOf_eq hw h, mapOf_eq hw' h']
      cases hm : r.map with
      | some _ => rfl
      | none =>
        cases hp : r.parent with
        | none => rfl
        | some p =>
          have := hw i r h p hp
          have hgn : r.given = none := by
            cases hq : r.given with
            | none => rfl
            | some _ => exact absurd hm (hg i r h (by simp [hq]))
          refine ih p (by omega) fun hm => hc ?_
          rw [chain_eq hw h, hgn, hp]
          exact List.mem_cons_of_mem _ hm

/-! ## Preservation -/

/-- The context that is current does not matter. -/
theorem maps_cur {x : Ctx} {born : List Nat} (h : Maps x born) (cur : Option Nat) (st : List (Option Nat)) :
    Maps { x with cur := cur, stack := st } born := ⟨h.wf, h.old, h.given, h.own, h.len, h.le, h.ok⟩

theorem settled_congr {x y : Ctx} {born born' : List Nat} (hw : Pkg15Components06.WF x.recs) (i : Nat)
    (hm : ∀ a : Nat, (x.recs[a]?).any (·.map.isSome) = true →
      (y.recs[a]?).any (·.map.isSome) = true ∧ born'.getD a 0 = born.getD a 0)
    (hk : ∀ i : Nat, (y.recs[i]?.map fun r : Rec => (r.given, r.parent)) =
      x.recs[i]?.map fun r : Rec => (r.given, r.parent))
    (hs : x.sets.length ≤ y.sets.length ∧ y.sets.take x.sets.length = x.sets)
    (h : Settled y born' i) : Settled x born i := by
  intro a ha hs1 b hb e he
  have hc : ∀ j, chain y.recs j = chain x.recs j := fun j => chain_congr hw j fun i _ => hk i
  refine h a (by rw [hc]; exact ha) (hm a hs1).1 b (by rw [hc]; exact hb) e ?_
  rw [(hm a hs1).2]
  rw [← hs.2, List.drop_take] at he
  exact List.mem_of_mem_take he

theorem given_setMap {x : Ctx} (h : ∀ (i : Nat) (r : Rec), x.recs[i]? = some r → r.given ≠ none → r.map ≠ none)
    (c : Nat) (m : CMap Val Val) (i : Nat) (r : Rec) (hr : (setMap x.recs c m)[i]? = some r)
    (hg : r.given ≠ none) : r.map ≠ none := by
  simp only [setMap_get] at hr
  split at hr
  · obtain ⟨r', _, rfl⟩ := Option.map_eq_some_iff.mp hr
    simp
  · exact h i r hr hg

theorem touch_none {x : Ctx} (h : x.cur = none) (born : List Nat) : touch x born = born := by simp [touch, h]

/-- The map of a context whose map exists stays when a map is stored. -/
theorem some_setMap (recs : List Rec) (c : Nat) (m : CMap Val Val) (a : Nat)
    (h : (recs[a]?).any (·.map.isSome) = true) : ((setMap recs c m)[a]?).any (·.map.isSome) = true := by
  rw [setMap_get]
  split
  · cases hr : recs[a]? with
    | none => simp [hr] at h
    | some r => simp
  · exact h

theorem touch_len (x : Ctx) (born : List Nat) : (touch x born).length = born.length := by
  unfold touch; split
  · rfl
  · split <;> simp

/-- The first call of a context is noted once (sec-getcontextmap step 3). -/
theorem touch_some {x : Ctx} (born : List Nat) (a : Nat) (h : (x.recs[a]?).any (·.map.isSome) = true) :
    (touch x born).getD a 0 = born.getD a 0 := by
  unfold touch
  split
  · rfl
  · next c _ =>
    split
    · next hn =>
      have e : c ≠ a := by
        rintro rfl
        cases hr : x.recs[c]? with
        | none => simp [hr] at h
        | some r => cases hm : r.map <;> simp [hr, hm] at h hn
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne e]
    · rfl

theorem touch_le {x : Ctx} {born : List Nat} (h : ∀ b ∈ born, b ≤ x.sets.length) :
    ∀ b ∈ touch x born, b ≤ x.sets.length := by
  intro b hb
  unfold touch at hb
  split at hb
  · exact h b hb
  · split at hb
    · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      · exact h b hb
      · exact Nat.le_refl _
    · exact h b hb

theorem own_setMap {x : Ctx}
    (h : ∀ (i : Nat) (r : Rec), x.recs[i]? = some r → r.map = none → ∀ e ∈ x.sets, e.1 ≠ i)
    (c : Nat) (m : CMap Val Val) (i : Nat) (r : Rec) (hr : (setMap x.recs c m)[i]? = some r)
    (hm : r.map = none) : c ≠ i ∧ ∀ e ∈ x.sets, e.1 ≠ i := by
  simp only [setMap_get] at hr
  split at hr
  · obtain ⟨r', _, rfl⟩ := Option.map_eq_some_iff.mp hr
    simp at hm
  · next e => exact ⟨e, h i r hr hm⟩

/-- GetContextMap keeps the invariant (sec-getcontextmap). -/
theorem maps_touch {x : Ctx} {born : List Nat} (h : Maps x born) {c : Nat} (_hc : x.cur = some c) :
    Maps { x with recs := setMap x.recs c (mapOf x.recs c) } (touch x born) := by
  have hk := fun i => setMap_gp x.recs c i (mapOf x.recs c)
  refine ⟨wf_congr h.wf hk, by simpa [setMap] using h.old, given_setMap h.given _ _,
    fun i r hr hm => (own_setMap h.own _ _ i r hr hm).2, by simpa [setMap, touch_len] using h.len,
    touch_le h.le, ?_⟩
  intro i hi hs
  simp only [setMap, List.length_modify] at hi
  have hs' : Settled x born i :=
    settled_congr (y := { x with recs := setMap x.recs c (mapOf x.recs c) }) h.wf i
      (fun a ha => ⟨some_setMap _ _ _ a ha, touch_some born a ha⟩) hk ⟨Nat.le_refl _, List.take_length⟩ hs
  show mapOf (setMap x.recs c (mapOf x.recs c)) i = _
  rw [mapOf_touch h.wf c i i (Nat.le_refl _), h.ok i hi hs',
    visible_congr (y := { x with recs := setMap x.recs c (mapOf x.recs c) }) h.wf i (fun i _ => hk i)
      (fun _ _ => rfl)]

/-- The entries visible to `c` after `setContext(k, v)` in `c` (context.set.own-component). -/
theorem visible_own {x : Ctx} (hw : Pkg15Components06.WF x.recs) {c : Nat} (hc : c < x.recs.length) (k v : Val)
    (recs' : List Rec) (hk : ∀ i : Nat, (recs'[i]?.map fun r : Rec => (r.given, r.parent)) =
      x.recs[i]?.map fun r : Rec => (r.given, r.parent)) :
    Ctx.visible { x with recs := recs', sets := x.sets ++ [(c, k, v)] } c = x.visible c ++ [(k, v)] := by
  obtain ⟨t, ht, hlt⟩ := chain_cons hw hc
  simp only [Ctx.visible, chain_congr hw c fun i _ => hk i, ht, List.reverse_cons,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  congr 1
  · apply flatMap_congr'
    intro a ha
    have := hlt a (List.mem_reverse.mp ha)
    simp only [Ctx.setsOf, givenOf_congr a (hk a), setBy_append]
    rw [setBy_one_other c a k v (by omega), List.append_nil]
  · simp only [Ctx.setsOf, givenOf_congr c (hk c), setBy_append, List.append_assoc]
    simp [setBy]

/-- A context without a map of its own sees what its parent sees: it has set nothing (sec-getcontextmap). -/
theorem visible_none {x : Ctx} (hw : Pkg15Components06.WF x.recs) {i p : Nat} {r : Rec} (hr : x.recs[i]? = some r)
    (hg : r.given = none) (hp : r.parent = some p) (hn : ∀ e ∈ x.sets, e.1 ≠ i) : x.visible i = x.visible p := by
  have ho : x.setsOf i = [] := by
    have h1 : givenOf x.recs i = [] := by simp [givenOf, hr, hg]
    have h2 : setBy x.sets [i] = [] := by
      simp only [setBy, List.filterMap_eq_nil_iff]
      intro e he
      simp [hn e he]
    simp [Ctx.setsOf, h1, h2]
  simp only [Ctx.visible]
  rw [chain_eq hw hr, hg, hp]
  simp [ho]

/-- `setContext` keeps the invariant when the map of the context exists (sec-setcontext step 3). -/
theorem maps_set_some {x : Ctx} {born : List Nat} (h : Maps x born) {c : Nat} (hc : c < x.recs.length) (k v : Val) :
    Maps { x with recs := setMap x.recs c (cset (canon k) v (mapOf x.recs c)), sets := x.sets ++ [(c, k, v)] }
      born := by
  generalize hM : cset (canon k) v (mapOf x.recs c) = M
  have hk := fun i => setMap_gp x.recs c i M
  have hw' : Pkg15Components06.WF (setMap x.recs c M) := wf_congr h.wf hk
  have hown : ∀ (i : Nat) (r : Rec), (setMap x.recs c M)[i]? = some r → r.map = none →
      ∀ e ∈ x.sets ++ [(c, k, v)], e.1 ≠ i := by
    intro i r hr hm e he
    obtain ⟨h1, h2⟩ := own_setMap h.own _ _ i r hr hm
    rcases List.mem_append.mp he with he | he
    · exact h2 e he
    · simp only [List.mem_singleton] at he; subst he; exact h1
  refine ⟨hw', ?_, given_setMap h.given _ _, hown, by simpa [setMap] using h.len, ?_, ?_⟩
  · intro e he
    simp only [setMap, List.length_modify]
    rcases List.mem_append.mp he with he | he
    · exact h.old e he
    · simp only [List.mem_singleton] at he; subst he; exact hc
  · intro b hb
    have := h.le b hb
    simp; omega
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hi hs
  simp only [setMap, List.length_modify] at hi
  have hs' : Settled x born i :=
    settled_congr (y := { x with recs := setMap x.recs c M, sets := x.sets ++ [(c, k, v)] }) h.wf i
      (fun a ha => ⟨some_setMap _ _ _ a ha, rfl⟩) hk ⟨by simp, by simp⟩ hs
  show mapOf (setMap x.recs c M) i = _
  by_cases e : i = c
  · subst e
    rw [visible_own h.wf hc k v _ hk, mapSets_append, ← h.ok i hc hs']
    simp [mapOf, nearF, setMap_get, List.getElem?_eq_getElem hc, ← hM, mapSets, SvelteRender.Comp.applySets]
  · have hct : ∀ j, chain (setMap x.recs c M) j = chain x.recs j := fun j => chain_congr h.wf j fun i _ => hk i
    by_cases hin : c ∈ chain x.recs i
    · -- an ancestor of `i` sets an entry: `i` has not called a context function yet, and sees what its parent sees
      have hr := List.getElem?_eq_getElem hi
      generalize x.recs[i] = r at hr
      have hr' : (setMap x.recs c M)[i]? = some r := by rw [setMap_get, ite_eq_right fun q => e q.symm, hr]
      have hmem : c ∈ (chain x.recs i).tail := by
        obtain ⟨t, ht, _⟩ := chain_cons h.wf hi
        rw [ht] at hin ⊢
        exact (List.mem_cons.mp hin).resolve_left fun q => e q.symm
      have hm : r.map = none := by
        cases hm : r.map with
        | none => rfl
        | some m =>
          exfalso
          have hb : born.getD i 0 ≤ x.sets.length := by
            have hl : i < born.length := by rw [h.len]; exact hi
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
            exact h.le _ (List.getElem_mem hl)
          refine hs i ?_ ?_ c ?_ (c, k, v) ?_ rfl
          · show i ∈ chain (setMap x.recs c M) i
            obtain ⟨t, ht, _⟩ := chain_cons h.wf hi
            rw [hct, ht]; simp
          · show ((setMap x.recs c M)[i]?).any (·.map.isSome) = true
            simp [hr', hm]
          · show c ∈ (chain (setMap x.recs c M) i).tail
            rw [hct]; exact hmem
          · show (c, k, v) ∈ (x.sets ++ [(c, k, v)]).drop _
            rw [List.drop_append_of_le_length hb]
            simp
      have hg : r.given = none := by
        cases hq : r.given with
        | none => rfl
        | some _ => exact absurd hm (h.given i r hr (by simp [hq]))
      have hce := chain_eq h.wf hr
      cases hp : r.parent with
      | none => rw [hce] at hmem; simp [hg, hp] at hmem
      | some p =>
        rw [mapOf_eq hw' hr', hm, hp]
        rw [visible_none (x := { x with recs := setMap x.recs c M, sets := x.sets ++ [(c, k, v)] }) hw' hr' hg hp
          (hown i r hr' hm)]
        have hpi := h.wf i r hr p hp
        refine ih p hpi (by simp only [setMap, List.length_modify]; omega) fun a ha => hs a ?_
        show a ∈ chain (setMap x.recs c M) i
        have ha : a ∈ chain (setMap x.recs c M) p := ha
        rw [hct] at ha ⊢
        rw [hce]; simp [hg, hp, ha]
    · rw [mapOf_other h.wf h.given c M i i (Nat.le_refl _) hin, h.ok i hi hs']
      rw [visible_congr (y := { x with recs := setMap x.recs c M, sets := x.sets ++ [(c, k, v)] }) h.wf i
        (fun i _ => hk i)]
      intro j hj
      simp only [setBy_append]
      rw [setBy_one_other c j k v (by rintro rfl; exact hin hj), List.append_nil]

/-- `setContext` keeps the invariant (sec-setcontext step 3). -/
theorem maps_set {x : Ctx} {born : List Nat} (h : Maps x born) {c : Nat} (hcur : x.cur = some c)
    (hc : c < x.recs.length) (k v : Val) :
    Maps { x with recs := setMap x.recs c (cset (canon k) v (mapOf x.recs c)), sets := x.sets ++ [(c, k, v)] }
      (touch x born) := by
  have h1 := maps_set_some (maps_touch h hcur) (c := c) (by simpa [setMap] using hc) k v
  simpa only [mapOf_touch h.wf c c c (Nat.le_refl _), setMap_setMap] using h1

/-- A new component context keeps the invariant (sec-instantiatecomponent steps 1-3, sec-mount step 2.b). -/
theorem maps_push {x : Ctx} {born : List Nat} (h : Maps x born) (hcur : ∀ p, x.cur = some p → p < x.recs.length)
    (g : Option (List (Val × Val))) (cur : Option Nat) :
    Maps { x with recs := x.recs ++ [⟨g, x.cur, g.map fun es => mapSets es []⟩], cur := cur }
      (born ++ [x.sets.length]) := by
  generalize hR : x.recs ++ [⟨g, x.cur, g.map fun es => mapSets es []⟩] = R
  have hlt : ∀ i, i < x.recs.length → R[i]? = x.recs[i]? := fun i hi => by
    rw [← hR, List.getElem?_append_left hi]
  have hnew : R[x.recs.length]? = some ⟨g, x.cur, g.map fun es => mapSets es []⟩ := by simp [← hR]
  have hlen : R.length = x.recs.length + 1 := by simp [← hR]
  have hcase : ∀ i, i < R.length → i < x.recs.length ∨ i = x.recs.length := by intro i hi; omega
  have hw : Pkg15Components06.WF R := by
    intro i r hr p hp
    rcases hcase i (List.getElem?_eq_some_iff.mp hr).1 with hi | rfl
    · rw [hlt i hi] at hr; exact h.wf i r hr p hp
    · rw [hnew] at hr; cases hr; exact hcur p hp
  have hchain : ∀ i, i < x.recs.length → chain R i = chain x.recs i := fun i hi =>
    chain_congr h.wf i fun j hj => by rw [hlt j (by omega)]
  have hborn : ∀ i, i < x.recs.length → (born ++ [x.sets.length]).getD i 0 = born.getD i 0 := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [h.len]; exact hi)]
  have hsettled : ∀ i, i < x.recs.length → Settled { x with recs := R, cur := cur } (born ++ [x.sets.length]) i →
      Settled x born i := by
    intro i hi hs a ha hm b hb e he
    have hal : a < x.recs.length := by
      have := chain_le h.wf i i (Nat.le_refl _) a ha; omega
    refine hs a ?_ ?_ b ?_ e ?_
    · show a ∈ chain R i; rw [hchain i hi]; exact ha
    · show (R[a]?).any _ = true; rw [hlt a hal]; exact hm
    · show b ∈ (chain R a).tail; rw [hchain a hal]; exact hb
    · rw [hborn a hal]; exact he
  have hvis : ∀ i, i < x.recs.length → Ctx.visible { x with recs := R, cur := cur } i = x.visible i := fun i hi =>
    visible_congr h.wf i (fun j hj => by show (R[j]?.map _) = _; rw [hlt j (by omega)]) fun _ _ => rfl
  have hmap : ∀ i, i < x.recs.length → mapOf R i = mapOf x.recs i := fun i hi =>
    mapOf_congr h.wf i fun j hj => by rw [hlt j (by omega)]
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have := h.old e he
    show e.1 < R.length
    omega
  · intro i r hr hg
    rcases hcase i (List.getElem?_eq_some_iff.mp hr).1 with hi | rfl
    · exact h.given i r (by rw [← hlt i hi]; exact hr) hg
    · have hr : R[x.recs.length]? = some r := hr
      rw [hnew] at hr; cases hr
      cases g <;> simp at hg ⊢
  · intro i r hr hm e he
    rcases hcase i (List.getElem?_eq_some_iff.mp hr).1 with hi | rfl
    · exact h.own i r (by rw [← hlt i hi]; exact hr) hm e he
    · have := h.old e he
      omega
  · show _ = R.length; simp [hlen, h.len]
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h.le b hb
    · simp only [List.mem_singleton] at hb; subst hb; exact Nat.le_refl _
  · intro i hi hs
    show mapOf R i = _
    rcases hcase i hi with hi | rfl
    · rw [hmap i hi, hvis i hi, h.ok i hi (hsettled i hi hs)]
    · have hown : Ctx.setsOf { x with recs := R, cur := cur } x.recs.length = g.getD [] := by
        show givenOf R _ ++ setBy x.sets _ = _
        rw [setBy_fresh h.old, List.append_nil]
        simp [givenOf, hnew]
      rw [mapOf_eq hw hnew]
      have hc := chain_eq hw hnew
      cases g with
      | some es =>
        simp only [Option.map_some, Ctx.visible]
        rw [hc]
        simp [hown]
      | none =>
        cases hp : x.cur with
        | none =>
          simp only [Option.map_none, Ctx.visible]
          rw [hc]
          simp [hown, hp, mapSets, SvelteRender.Comp.applySets]
        | some p =>
          have hpl := hcur p hp
          have hc' : chain R x.recs.length = x.recs.length :: chain x.recs p := by
            rw [hc]; simp only [hp]; rw [hchain p hpl]
          have hsp : Settled { x with recs := R, cur := cur } (born ++ [x.sets.length]) p := by
            intro a ha
            refine hs a ?_
            show a ∈ chain R x.recs.length
            rw [hc', ← hchain p hpl]
            exact List.mem_cons_of_mem _ ha
          simp only [Option.map_none]
          rw [hmap p hpl, h.ok p hpl (hsettled p hpl hsp), ← hvis p hpl]
          simp only [Ctx.visible]
          rw [show chain ({ x with recs := R, cur := cur } : Ctx).recs x.recs.length = _ from hc',
            show chain ({ x with recs := R, cur := cur } : Ctx).recs p = _ from hchain p hpl]
          simp [hown]

/-! ## The context functions in closed form -/

section closed
variable {x : Ctx} {born : List Nat} (h : Maps x born) {c : Nat} (hc : x.cur = some c) (hl : c < x.recs.length)
include h hc hl

theorem get_closed (k : Val) : x.get k =
    ({ x with recs := setMap x.recs c (mapOf x.recs c) }, .val ((cget (canon k) (mapOf x.recs c)).getD .undef)) := by
  simp only [Ctx.get, getMap_eq h.wf hc hl]

theorem has_closed (k : Val) : x.has k =
    ({ x with recs := setMap x.recs c (mapOf x.recs c) }, .val (.bool (cget (canon k) (mapOf x.recs c)).isSome)) := by
  simp only [Ctx.has, getMap_eq h.wf hc hl]

theorem all_closed : x.all =
    ({ x with recs := setMap x.recs c (mapOf x.recs c) }, .map (mapOf x.recs c)) := by
  simp only [Ctx.all, getMap_eq h.wf hc hl]

theorem set_closed (k v : Val) : x.set k v =
    ({ x with recs := setMap x.recs c (cset (canon k) v (mapOf x.recs c)), sets := x.sets ++ [(c, k, v)] },
      .val v) := by
  simp only [Ctx.set, getMap_eq h.wf hc hl, setMap_setMap]

end closed

/-- The value of a key in the map that GetContextMap gives for `c`: the value that the nearest context from
    `c` outwards has set last (context.get.nearest). -/
theorem cget_mapOf {x : Ctx} {born : List Nat} (h : Maps x born) {c : Nat} (hl : c < x.recs.length)
    (hs : Settled x born c) (k : Val) : cget (canon k) (mapOf x.recs c) = x.nearest c k := by
  rw [h.ok c hl hs, cget_visible]

end SvelteRender.Pkg15Components07
