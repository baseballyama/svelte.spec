/-
  Annex D.6 (SvelteRender), package 15-components-06: the invariant of the component contexts
  (sec-getcontextmap). At every point of every program, the map of the current context, which
  GetContextMap copies along [[Parent]] on first use, holds the entries that the context and its
  ancestors have set (`Inv`, `inv_run`).

  * SameValueZero is an equivalence, and is equality of the keys that a Map stores (`svz_iff`,
    context.key).
  * The laws of a Map that `setContext` calls fill: `cget_mapSets`, `ckeys_mapSets` (context.all).
  * `Inv` and its preservation by every step: `inv_step`, `inv_run`.
-/
import SvelteRender.Pkg15Components06

namespace SvelteRender.Pkg15Components06

open SvelteRender.Comp (CMap cset cget ckeys applySets addKeys cget_cset ckeys_applySets
  applySets_append)
open SvelteRender.Pkg09ControlFlow05 (JNum)

/-! ## SameValueZero -/

/-- **SameValueZero is equality of the stored keys** (context.key): two values are the same key exactly
    when the Map stores the same key for them, that is when they are equal or are +0 and -0. -/
theorem svz_iff (a b : Val) : svz a b = true ↔ canon a = canon b := by
  cases a with
  | num x => cases b with
    | num y => cases x <;> cases y <;> simp [svz, numSvz, canon] <;> exact eq_comm
    | _ => cases x <;> simp [svz, canon]
  | _ => cases b with
    | num y => cases y <;> simp [svz, canon]
    | _ => simp [svz, canon]

theorem svz_refl (a : Val) : svz a a = true := (svz_iff a a).mpr rfl

theorem svz_comm (a b : Val) : svz a b = svz b a := by
  rw [Bool.eq_iff_iff, svz_iff, svz_iff]; exact eq_comm

theorem svz_eq (a b : Val) : svz a b = decide (canon a = canon b) := by
  rw [Bool.eq_iff_iff, svz_iff]; simp

/-! ## Maps -/

theorem lastSet_append (k : Val) (xs ys : List (Val × Val)) :
    lastSet k (xs ++ ys) = (lastSet k ys).or (lastSet k xs) := by
  simp only [lastSet, List.reverse_append, List.find?_append]
  cases (ys.reverse.find? fun e => svz e.1 k) <;> simp

theorem lastSet_one (k k' v : Val) :
    lastSet k [(k', v)] = if svz k' k then some v else none := by
  simp only [lastSet, List.reverse_singleton, List.find?_singleton]
  split <;> rfl

theorem lastSet_none (k : Val) (xs : List (Val × Val)) :
    lastSet k xs = none ↔ ∀ e ∈ xs, svz e.1 k = false := by
  simp [lastSet]

theorem lastSet_flatMap {α : Type} (k : Val) (f : α → List (Val × Val)) (xs : List α) :
    lastSet k (xs.reverse.flatMap f) = xs.findSome? fun a => lastSet k (f a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.reverse_cons, List.flatMap_append, lastSet_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.findSome?_cons]
    cases lastSet k (f a) <;> rfl

theorem mapSets_append (xs ys : List (Val × Val)) (m : CMap Val Val) :
    mapSets (xs ++ ys) m = mapSets ys (mapSets xs m) := by
  simp [mapSets, applySets_append]

theorem cget_mapSets (k : Val) (es : List (Val × Val)) (m : CMap Val Val) :
    cget (canon k) (mapSets es m) = (lastSet k es).or (cget (canon k) m) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨k', v⟩ := e
    have h : lastSet k ((k', v) :: es) = (lastSet k es).or (if svz k' k then some v else none) := by
      rw [← lastSet_one, ← lastSet_append]; rfl
    show cget (canon k) (mapSets es (cset (canon k') v m)) = _
    rw [ih, cget_cset, h, svz_eq]
    cases lastSet k es with
    | some w => rfl
    | none => by_cases hk : canon k' = canon k <;> simp [hk]

theorem addKeys_eraseDups (ks : List Val) : ∀ acc : List Val,
    addKeys acc ks = acc ++ (ks.filter fun k => !acc.contains k).eraseDups := by
  induction ks with
  | nil => intro acc; simp [addKeys]
  | cons k ks ih =>
    intro acc
    by_cases h : k ∈ acc
    · simp [addKeys, h, ih]
    · simp only [addKeys, h, ite_false, ih]
      rw [List.filter_cons_of_pos (by simp [h]), List.eraseDups_cons, List.append_assoc,
        List.singleton_append, List.filter_filter]
      congr 3
      apply List.filter_congr
      intro x _
      by_cases hx : x = k <;> simp [hx]

/-- The keys of the Map are the keys of the entries, each at its first place (context.all). -/
theorem ckeys_mapSets (es : List (Val × Val)) :
    ckeys (mapSets es []) = (es.map fun e => canon e.1).eraseDups := by
  simp only [mapSets, ckeys_applySets, addKeys_eraseDups]
  have h : ∀ l : List Val, l.filter (fun k => !(ckeys ([] : CMap Val Val)).contains k) = l :=
    fun l => List.filter_eq_self.mpr fun a _ => by simp [ckeys]
  rw [h]
  simp [ckeys, Function.comp_def]

/-! ## The chain of ancestors -/

/-- A parent is older than its child (sec-instantiatecomponent step 1, sec-mount step 2.b). -/
def WF (recs : List Rec) : Prop :=
  ∀ (i : Nat) (r : Rec), recs[i]? = some r → ∀ p, r.parent = some p → p < i

theorem chainF_congr {recs recs' : List Rec} (hw : WF recs) : ∀ (n m c : Nat), c < n → c < m →
    (∀ i : Nat, i ≤ c → (recs'[i]?.map fun r : Rec => (r.given, r.parent)) =
      recs[i]?.map fun r : Rec => (r.given, r.parent)) →
    chainF recs' n (some c) = chainF recs m (some c) := by
  intro n
  induction n with
  | zero => intro m c h; omega
  | succ n ih =>
    intro m c hn hm hk
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := hk c (Nat.le_refl _)
    simp only [chainF]
    cases h1 : recs[c]? with
    | none => simp only [h1, Option.map_none, Option.map_eq_none_iff] at h; simp [h]
    | some r =>
      simp only [h1, Option.map_some, Option.map_eq_some_iff] at h
      obtain ⟨r', h2, h3⟩ := h
      obtain ⟨hg, hp⟩ := Prod.mk.inj h3
      simp only [h2, hg]
      cases r.given with
      | some _ => rfl
      | none =>
        rw [hp]
        cases hq : r.parent with
        | none => cases n <;> cases m <;> rfl
        | some p =>
          have := hw c r h1 p hq
          simp only
          rw [ih m p (by omega) (by omega) (fun i hi => hk i (by omega))]

theorem chain_congr {recs recs' : List Rec} (hw : WF recs) (c : Nat)
    (hk : ∀ i : Nat, i ≤ c → (recs'[i]?.map fun r : Rec => (r.given, r.parent)) =
      recs[i]?.map fun r : Rec => (r.given, r.parent)) : chain recs' c = chain recs c :=
  chainF_congr hw _ _ c (by omega) (by omega) hk

/-- The current context comes first, then its ancestors, up to a root context with the `context`
    option (sec-getcontextmap, context.mount-option). -/
theorem chain_eq {recs : List Rec} (hw : WF recs) {c : Nat} {r : Rec} (h : recs[c]? = some r) :
    chain recs c = c :: (match r.given, r.parent with
      | none, some p => chain recs p
      | _, _ => []) := by
  have : chain recs c = c :: (match r.given with
      | some _ => []
      | none => chainF recs c r.parent) := by simp only [chain, chainF, h]; cases r.given <;> rfl
  rw [this]
  cases r.given with
  | some _ => rfl
  | none =>
    cases hq : r.parent with
    | none => cases c <;> rfl
    | some p =>
      have := hw c r h p hq
      simp only
      rw [chain, chainF_congr hw c (p + 1) p (by omega) (by omega) (fun _ _ => rfl)]

theorem chain_le {recs : List Rec} (hw : WF recs) : ∀ (n c : Nat), c ≤ n → ∀ a ∈ chain recs c, a ≤ c := by
  intro n
  induction n with
  | zero =>
    intro c hc a ha
    cases h : recs[c]? with
    | none => simp [chain, chainF, h] at ha
    | some r =>
      rw [chain_eq hw h] at ha
      cases hg : r.given <;> cases hp : r.parent <;> simp only [hg, hp, List.mem_singleton] at ha <;> try omega
      have := hw c r h _ hp; omega
  | succ n ih =>
    intro c hc a ha
    cases h : recs[c]? with
    | none => simp [chain, chainF, h] at ha
    | some r =>
      rw [chain_eq hw h] at ha
      cases hg : r.given <;> cases hp : r.parent <;> simp only [hg, hp, List.mem_singleton] at ha <;> try omega
      rename_i p
      have := hw c r h _ hp
      rcases List.mem_cons.mp ha with ha | ha
      · omega
      · have := ih p (by omega) a ha; omega

/-- The chain of `c` is `c` and older contexts (context.get.nearest). -/
theorem chain_cons {recs : List Rec} (hw : WF recs) {c : Nat} (h : c < recs.length) :
    ∃ t, chain recs c = c :: t ∧ ∀ a ∈ t, a < c := by
  have h1 := List.getElem?_eq_getElem h
  refine ⟨_, chain_eq hw h1, ?_⟩
  intro a ha
  cases hg : recs[c].given <;> cases hp : recs[c].parent <;> simp only [hg, hp, List.not_mem_nil] at ha
  have := hw c _ h1 _ hp
  have := chain_le hw _ _ (Nat.le_refl _) a ha
  omega

theorem nearF_congr {recs recs' : List Rec} (hw : WF recs) : ∀ (n m c : Nat), c < n → c < m →
    (∀ i : Nat, i ≤ c → (recs'[i]?.map fun r : Rec => (r.map, r.parent)) =
      recs[i]?.map fun r : Rec => (r.map, r.parent)) →
    nearF recs' n (some c) = nearF recs m (some c) := by
  intro n
  induction n with
  | zero => intro m c h; omega
  | succ n ih =>
    intro m c hn hm hk
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := hk c (Nat.le_refl _)
    simp only [nearF]
    cases h1 : recs[c]? with
    | none => simp only [h1, Option.map_none, Option.map_eq_none_iff] at h; simp [h]
    | some r =>
      simp only [h1, Option.map_some, Option.map_eq_some_iff] at h
      obtain ⟨r', h2, h3⟩ := h
      obtain ⟨hg, hp⟩ := Prod.mk.inj h3
      simp only [h2, hg]
      cases r.map with
      | some _ => rfl
      | none =>
        rw [hp]
        cases hq : r.parent with
        | none => cases n <;> cases m <;> rfl
        | some p =>
          have := hw c r h1 p hq
          simp only
          rw [ih m p (by omega) (by omega) (fun i hi => hk i (by omega))]

/-- The map that GetContextMap returns for the context `c` (sec-getcontextmap step 4). -/
def mapOf (recs : List Rec) (c : Nat) : CMap Val Val := nearF recs (c + 1) (some c)

theorem mapOf_congr {recs recs' : List Rec} (hw : WF recs) (c : Nat)
    (hk : ∀ i : Nat, i ≤ c → (recs'[i]?.map fun r : Rec => (r.map, r.parent)) =
      recs[i]?.map fun r : Rec => (r.map, r.parent)) : mapOf recs' c = mapOf recs c :=
  nearF_congr hw _ _ c (by omega) (by omega) hk

theorem setMap_get (recs : List Rec) (c i : Nat) (m : CMap Val Val) :
    (setMap recs c m)[i]? = if c = i then recs[i]?.map (fun r => { r with map := some m }) else recs[i]? := by
  simp only [setMap, List.getElem?_modify]
  split <;> simp [*]

theorem setMap_gp (recs : List Rec) (c i : Nat) (m : CMap Val Val) :
    ((setMap recs c m)[i]?.map fun r : Rec => (r.given, r.parent)) = recs[i]?.map fun r : Rec => (r.given, r.parent) := by
  rw [setMap_get]; split
  · simp [Function.comp_def]
  · rfl

theorem setMap_setMap (recs : List Rec) (c : Nat) (m m' : CMap Val Val) :
    setMap (setMap recs c m) c m' = setMap recs c m' := by
  apply List.ext_getElem?
  intro i
  simp only [setMap_get]
  split <;> simp [Function.comp_def]

/-- GetContextMap in closed form (sec-getcontextmap): the map is `mapOf`, and it is the [[Contexts]] of the
    current context afterwards. -/
theorem getMap_eq {x : Ctx} (hw : WF x.recs) {c : Nat} (hc : x.cur = some c) (h : c < x.recs.length) :
    x.getMap = some (c, mapOf x.recs c, { x with recs := setMap x.recs c (mapOf x.recs c) }) := by
  have h1 := List.getElem?_eq_getElem h
  simp only [Ctx.getMap, hc, h1]
  cases hm : x.recs[c].map with
  | some m =>
    have hmo : mapOf x.recs c = m := by simp [mapOf, nearF, h1, hm]
    have : setMap x.recs c m = x.recs := by
      apply List.ext_getElem?
      intro i
      rw [setMap_get]
      split
      · next e =>
        subst e
        rw [h1]; simp only [Option.map_some, Option.some.injEq]
        rw [← hm]
      · rfl
    obtain ⟨recs, cur, stack, sets⟩ := x
    simp only at hc hmo this
    simp [hmo, this, hc]
  | none =>
    have hmo : mapOf x.recs c = nearF x.recs x.recs.length x.recs[c].parent := by
      simp only [mapOf, nearF, h1, hm]
      cases hp : x.recs[c].parent with
      | none => cases c <;> cases x.recs.length <;> rfl
      | some p =>
        have := hw c _ h1 p hp
        exact nearF_congr hw _ _ p (by omega) (by omega) (fun _ _ => rfl)
    simp [hmo]

/-! ## The invariant -/

/-- What holds of the component contexts at every point of a program (sec-getcontextmap). `ok`: the
    map of the current context, and of every context that becomes current again, holds the visible
    entries. `time`: these entries, from the outermost ancestor to the instance, are in time order. -/
structure Inv (x : Ctx) : Prop where
  wf : WF x.recs
  old : ∀ e ∈ x.sets, e.1 < x.recs.length
  given : ∀ (i : Nat) (r : Rec), x.recs[i]? = some r → r.given ≠ none → r.map ≠ none
  lt : ∀ c, some c ∈ x.cur :: x.stack → c < x.recs.length
  desc : (x.cur :: x.stack).Pairwise fun a b => ∀ c d, a = some c → b = some d → d < c
  ok : ∀ c, some c ∈ x.cur :: x.stack → mapOf x.recs c = mapSets (x.visible c) []
  time : ∀ c, some c ∈ x.cur :: x.stack → x.visible c =
    (chain x.recs c).reverse.flatMap (givenOf x.recs) ++ setBy x.sets (chain x.recs c)

theorem inv_init : Inv ⟨[], none, [], []⟩ := by
  constructor <;> simp [WF]

/-- Every context function leaves the contexts, or creates the map of the current one, or sets an entry
    of it (sec-context-functions). -/
inductive Acts (x : Ctx) : Ctx → Prop where
  | same : Acts x x
  | touch {c : Nat} (hc : x.cur = some c) :
      Acts x { x with recs := setMap x.recs c (mapOf x.recs c) }
  | sets {c : Nat} (hc : x.cur = some c) (k v : Val) :
      Acts x { x with recs := setMap x.recs c (cset (canon k) v (mapOf x.recs c))
                      sets := x.sets ++ [(c, k, v)] }

theorem setBy_append (xs ys : List (Nat × Val × Val)) (cs : List Nat) :
    setBy (xs ++ ys) cs = setBy xs cs ++ setBy ys cs := by simp [setBy]

theorem givenOf_congr {recs recs' : List Rec} (a : Nat)
    (h : (recs'[a]?.map fun r : Rec => (r.given, r.parent)) = recs[a]?.map fun r : Rec => (r.given, r.parent)) :
    givenOf recs' a = givenOf recs a := by
  simp only [givenOf]
  cases h1 : recs[a]? with
  | none => simp only [h1, Option.map_none, Option.map_eq_none_iff] at h; simp [h]
  | some r =>
    simp only [h1, Option.map_some, Option.map_eq_some_iff] at h
    obtain ⟨r', h2, h3⟩ := h
    simp [h2, (Prod.mk.inj h3).1]

theorem flatMap_congr' {α β : Type} {f g : α → List β} (l : List α) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} (l : List α) (h : ∀ a ∈ l, f a = g a) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

/-- The entries visible to a context after a step that keeps the older records. -/
theorem visible_congr {x y : Ctx} (hw : WF x.recs) (c : Nat)
    (hk : ∀ i : Nat, i ≤ c → (y.recs[i]?.map fun r : Rec => (r.given, r.parent)) =
      x.recs[i]?.map fun r : Rec => (r.given, r.parent))
    (hs : ∀ i ∈ chain x.recs c, setBy y.sets [i] = setBy x.sets [i]) :
    y.visible c = x.visible c := by
  simp only [Ctx.visible, chain_congr hw c hk]
  apply flatMap_congr'
  intro a ha
  have ha := List.mem_reverse.mp ha
  simp only [Ctx.setsOf, hs a ha, givenOf_congr a (hk a (chain_le hw _ _ (Nat.le_refl _) a ha))]

theorem time_congr {recs recs' : List Rec} (hw : WF recs) (c : Nat)
    (hk : ∀ i : Nat, i ≤ c → (recs'[i]?.map fun r : Rec => (r.given, r.parent)) =
      recs[i]?.map fun r : Rec => (r.given, r.parent)) :
    (chain recs' c).reverse.flatMap (givenOf recs') = (chain recs c).reverse.flatMap (givenOf recs) := by
  rw [chain_congr hw c hk]
  apply flatMap_congr'
  intro a ha
  exact givenOf_congr a (hk a (chain_le hw _ _ (Nat.le_refl _) a (List.mem_reverse.mp ha)))

theorem wf_congr {recs recs' : List Rec} (hw : WF recs)
    (hk : ∀ i : Nat, (recs'[i]?.map fun r : Rec => (r.given, r.parent)) =
      recs[i]?.map fun r : Rec => (r.given, r.parent)) : WF recs' := by
  intro i r hr p hp
  have h := hk i
  rw [hr] at h
  obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp h.symm
  exact hw i r' h1 p (by rw [(Prod.mk.inj h2).2]; exact hp)

/-- The contexts that become current again are older than the current one (sec-instantiatecomponent
    step 6). -/
theorem stack_lt {x : Ctx} (h : Inv x) {c d : Nat} (hc : x.cur = some c) (hd : some d ∈ x.stack) : d < c := by
  have := (List.pairwise_cons.mp h.desc).1 (some d) hd c d hc rfl
  exact this

theorem setBy_one_other (c a : Nat) (k v : Val) (h : a ≠ c) : setBy [(c, k, v)] [a] = [] := by
  simp [setBy, Ne.symm h]

/-- The entries visible to the current context after `setContext(k, v)` (context.set.own-component). -/
theorem visible_set {x : Ctx} (h : Inv x) {c : Nat} (hc : x.cur = some c) (k v : Val)
    (recs' : List Rec) (hk : ∀ i : Nat, (recs'[i]?.map fun r : Rec => (r.given, r.parent)) =
      x.recs[i]?.map fun r : Rec => (r.given, r.parent)) :
    Ctx.visible { x with recs := recs', sets := x.sets ++ [(c, k, v)] } c = x.visible c ++ [(k, v)] := by
  obtain ⟨t, ht, hlt⟩ := chain_cons h.wf (h.lt c (by simp [hc]))
  simp only [Ctx.visible, chain_congr h.wf c fun i _ => hk i, ht, List.reverse_cons,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  congr 1
  · apply flatMap_congr'
    intro a ha
    have := hlt a (List.mem_reverse.mp ha)
    simp only [Ctx.setsOf, givenOf_congr a (hk a), setBy_append]
    rw [setBy_one_other c a k v (by omega), List.append_nil]
  · simp only [Ctx.setsOf, givenOf_congr c (hk c), setBy_append, List.append_assoc]
    simp [setBy]

theorem inv_acts {x y : Ctx} (h : Inv x) (ha : Acts x y) : Inv y := by
  cases ha with
  | same => exact h
  | touch hc =>
    rename_i c
    have hk := fun i => setMap_gp x.recs c i (mapOf x.recs c)
    have hcl := h.lt c (by simp [hc])
    have hm : ∀ d, some d ∈ x.cur :: x.stack →
        mapOf (setMap x.recs c (mapOf x.recs c)) d = mapOf x.recs d := by
      intro d hd
      by_cases e : d = c
      · subst e
        simp [mapOf, nearF, setMap_get, List.getElem?_eq_getElem hcl]
      · have hd' : d < c := by
          rcases List.mem_cons.mp hd with hd | hd
          · rw [hc] at hd; cases hd; exact absurd rfl e
          · exact stack_lt h hc hd
        apply mapOf_congr h.wf
        intro i hi
        rw [setMap_get, ite_eq_right (by omega)]
    refine ⟨wf_congr h.wf hk, by simpa [setMap] using h.old, ?_, by simpa [setMap] using h.lt, h.desc, ?_, ?_⟩
    · intro i r hr hg
      simp only [setMap_get] at hr
      split at hr
      · obtain ⟨r', _, rfl⟩ := Option.map_eq_some_iff.mp hr
        simp
      · exact h.given i r hr hg
    · intro d hd
      rw [hm d hd, h.ok d hd, visible_congr (y := { x with recs := setMap x.recs c (mapOf x.recs c) })
        h.wf d (fun i _ => hk i) (fun _ _ => rfl)]
    · intro d hd
      rw [visible_congr (y := { x with recs := setMap x.recs c (mapOf x.recs c) })
        h.wf d (fun i _ => hk i) (fun _ _ => rfl), h.time d hd,
        time_congr h.wf d (fun i _ => hk i), chain_congr h.wf d (fun i _ => hk i)]
  | sets hc k v =>
    rename_i c
    generalize hM : cset (canon k) v (mapOf x.recs c) = M
    have hk := fun i => setMap_gp x.recs c i M
    have hcl := h.lt c (by simp [hc])
    have hlt : ∀ d, some d ∈ x.cur :: x.stack → d ≠ c → d < c := by
      intro d hd e
      rcases List.mem_cons.mp hd with hd | hd
      · rw [hc] at hd; cases hd; exact absurd rfl e
      · exact stack_lt h hc hd
    have hv : ∀ d, d < c → Ctx.visible { x with recs := setMap x.recs c M, sets := x.sets ++ [(c, k, v)] } d
        = x.visible d := by
      intro d hd
      apply visible_congr h.wf d (fun i _ => hk i)
      intro i hi
      have := chain_le h.wf _ _ (Nat.le_refl _) i hi
      simp only [setBy_append]
      rw [setBy_one_other c i k v (by omega), List.append_nil]
    refine ⟨wf_congr h.wf hk, ?_, ?_, by simpa [setMap] using h.lt, h.desc, ?_, ?_⟩
    · intro e he
      simp only [setMap, List.length_modify]
      rcases List.mem_append.mp he with he | he
      · exact h.old e he
      · simp only [List.mem_singleton] at he; subst he; exact hcl
    · intro i r hr hg
      simp only [setMap_get] at hr
      split at hr
      · obtain ⟨r', _, rfl⟩ := Option.map_eq_some_iff.mp hr
        simp
      · exact h.given i r hr hg
    · intro d hd
      by_cases e : d = c
      · subst e
        rw [visible_set h hc k v _ hk, mapSets_append, ← h.ok d hd]
        simp [mapOf, nearF, setMap_get, List.getElem?_eq_getElem hcl, ← hM, mapSets, applySets]
      · rw [hv d (hlt d hd e), ← h.ok d hd]
        apply mapOf_congr h.wf
        intro i hi
        rw [setMap_get, ite_eq_right (by have := hlt d hd e; omega)]
    · intro d hd
      simp only
      rw [time_congr h.wf d (fun i _ => hk i), chain_congr h.wf d (fun i _ => hk i), setBy_append,
        ← List.append_assoc, ← h.time d hd]
      by_cases e : d = c
      · subst e
        obtain ⟨t, ht, _⟩ := chain_cons h.wf hcl
        rw [visible_set h hc k v _ hk]
        simp [setBy, ht]
      · have hd' := hlt d hd e
        rw [hv d hd']
        have : c ∉ chain x.recs d := fun hm => by
          have := chain_le h.wf _ _ (Nat.le_refl _) c hm; omega
        simp [setBy, this]

theorem setBy_fresh {sets : List (Nat × Val × Val)} {n : Nat} (h : ∀ e ∈ sets, e.1 < n) : setBy sets [n] = [] := by
  simp only [setBy, List.filterMap_eq_nil_iff, List.mem_singleton]
  intro e he
  rw [ite_eq_right (by have := h e he; omega)]

theorem push_get_lt (x : Ctx) (g : Option (List (Val × Val))) {i : Nat} (h : i < x.recs.length) :
    (x.push g).recs[i]? = x.recs[i]? := by
  simp [Ctx.push, List.getElem?_append_left h]

theorem push_get_new (x : Ctx) (g : Option (List (Val × Val))) :
    (x.push g).recs[x.recs.length]? = some ⟨g, x.cur, g.map fun es => mapSets es []⟩ := by
  simp [Ctx.push]

theorem wf_push {x : Ctx} (h : Inv x) (g : Option (List (Val × Val))) : WF (x.push g).recs := by
  intro i r hr p hp
  by_cases hi : i < x.recs.length
  · rw [push_get_lt x g hi] at hr; exact h.wf i r hr p hp
  · have hl : i < (x.push g).recs.length := (List.getElem?_eq_some_iff.mp hr).1
    have : i = x.recs.length := by simp [Ctx.push] at hl; omega
    subst this
    rw [push_get_new] at hr
    cases hr
    exact h.lt p (by simp only at hp; simp [hp])

/-- The chain of a new context (sec-instantiatecomponent step 1, sec-mount step 2.b): with the
    `context` option it is the context alone, and otherwise the current context and its ancestors
    follow. -/
theorem chain_push {x : Ctx} (h : Inv x) (g : Option (List (Val × Val))) :
    chain (x.push g).recs x.recs.length = x.recs.length :: (match (generalizing := false) g, x.cur with
      | none, some p => chain x.recs p
      | _, _ => []) := by
  rw [chain_eq (wf_push h g) (push_get_new x g)]
  cases g with
  | some _ => rfl
  | none =>
    cases hc : x.cur with
    | none => rfl
    | some p =>
      have := h.lt p (by simp [hc])
      simp only
      rw [chain_congr h.wf p fun i hi => by rw [push_get_lt x _ (by omega)]]

theorem inv_push {x : Ctx} (h : Inv x) (g : Option (List (Val × Val))) : Inv (x.push g) := by
  have hold : ∀ d, d < x.recs.length → ∀ i, i ≤ d → (x.push g).recs[i]? = x.recs[i]? :=
    fun d hd i hi => push_get_lt x g (by omega)
  have hvold : ∀ d, d < x.recs.length → (x.push g).visible d = x.visible d := fun d hd =>
    visible_congr h.wf d (fun i hi => by rw [hold d hd i hi]) (fun _ _ => rfl)
  have hgn : givenOf (x.push g).recs x.recs.length = g.getD [] := by simp [givenOf, push_get_new]
  have hsn : (x.push g).setsOf x.recs.length = g.getD [] := by
    show givenOf (x.push g).recs x.recs.length ++ setBy x.sets [x.recs.length] = _
    rw [hgn, setBy_fresh h.old, List.append_nil]
  have hmem : ∀ d, some d ∈ (x.push g).cur :: (x.push g).stack →
      d = x.recs.length ∨ some d ∈ x.cur :: x.stack := by
    intro d hd
    rcases List.mem_cons.mp hd with hd | hd
    · simp only [Ctx.push, Option.some.injEq] at hd; exact .inl hd
    · exact .inr hd
  have hvn : (x.push g).visible x.recs.length = (match (generalizing := false) g, x.cur with
      | none, some p => x.visible p
      | _, _ => g.getD []) := by
    simp only [Ctx.visible]
    rw [chain_push h g]
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hsn]
    cases g with
    | some _ => rfl
    | none =>
      cases hc : x.cur with
      | none => rfl
      | some p =>
        have hp := h.lt p (by simp [hc])
        have := hvold p hp
        simp only [Ctx.visible] at this
        rw [chain_congr h.wf p fun i hi => by rw [hold p hp i hi]] at this
        simpa using this
  refine ⟨wf_push h g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have := h.old e he
    simp [Ctx.push]; omega
  · intro i r hr hg
    by_cases hi : i < x.recs.length
    · rw [push_get_lt x g hi] at hr; exact h.given i r hr hg
    · have hl : i < (x.push g).recs.length := (List.getElem?_eq_some_iff.mp hr).1
      have : i = x.recs.length := by simp [Ctx.push] at hl; omega
      subst this
      rw [push_get_new] at hr
      cases hr
      cases g <;> simp at hg ⊢
  · intro d hd
    have : (x.push g).recs.length = x.recs.length + 1 := by simp [Ctx.push]
    rcases hmem d hd with e | hd
    · omega
    · have := h.lt d hd; omega
  · show List.Pairwise _ (some x.recs.length :: x.cur :: x.stack)
    refine List.pairwise_cons.mpr ⟨?_, h.desc⟩
    intro b hb c d hc hd
    cases hc; subst hd
    exact h.lt d hb
  · intro d hd
    rcases hmem d hd with e | hd
    · subst e
      rw [hvn]
      cases g with
      | some es => simp [mapOf, nearF, push_get_new]
      | none =>
        cases hc : x.cur with
        | none =>
          simp only [mapOf, nearF, push_get_new, hc, Option.map_none]
          cases x.recs.length <;> rfl
        | some p =>
          have hp := h.lt p (by simp [hc])
          simp only [mapOf, nearF, push_get_new, hc, Option.map_none]
          rw [← h.ok p (by simp [hc])]
          exact nearF_congr h.wf _ _ p hp (by omega) fun i hi => by rw [hold p hp i hi]
    · have hl := h.lt d hd
      rw [hvold d hl, ← h.ok d hd]
      exact mapOf_congr h.wf d fun i hi => by rw [hold d hl i hi]
  · intro d hd
    rcases hmem d hd with e | hd
    · subst e
      rw [hvn, chain_push h g]
      simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hgn]
      have hs : ∀ cs, setBy (x.push g).sets (x.recs.length :: cs) = setBy x.sets cs := by
        intro cs
        simp only [setBy, Ctx.push]
        apply filterMap_congr'
        intro e he
        have := h.old e he
        have : e.1 ≠ x.recs.length := by omega
        simp [this]
      rw [hs]
      cases g with
      | some _ => simp [setBy]
      | none =>
        cases hc : x.cur with
        | none => simp [setBy]
        | some p =>
          have hp := h.lt p (by simp [hc])
          simp only [Option.getD_none, List.append_nil]
          rw [h.time p (by simp [hc])]
          congr 1
          have := time_congr (recs' := (x.push none).recs) h.wf p fun i hi => by rw [hold p hp i hi]
          rw [← this, chain_congr h.wf p fun i hi => by rw [hold p hp i hi]]
    · have hl := h.lt d hd
      have hk : ∀ i : Nat, i ≤ d → ((x.push g).recs[i]?.map fun r : Rec => (r.given, r.parent)) =
          x.recs[i]?.map fun r : Rec => (r.given, r.parent) := fun i hi => by rw [hold d hl i hi]
      rw [hvold d hl, h.time d hd, time_congr h.wf d hk, chain_congr h.wf d hk]
      rfl

theorem inv_pop {x : Ctx} (h : Inv x) : Inv x.pop := by
  unfold Ctx.pop
  split
  · exact h
  · next c cs e =>
    have hs : ∀ d, some d ∈ c :: cs → some d ∈ x.cur :: x.stack := by
      intro d hd; rw [e]; exact List.mem_cons_of_mem _ hd
    exact ⟨h.wf, h.old, h.given, fun d hd => h.lt d (hs d hd),
      by have := h.desc; rw [e] at this; exact (List.pairwise_cons.mp this).2,
      fun d hd => h.ok d (hs d hd), fun d hd => h.time d (hs d hd)⟩

/-! ## The context functions in closed form -/

section closed
variable {x : Ctx} (h : Inv x) {c : Nat} (hc : x.cur = some c)
include h hc

theorem getMap_inv : x.getMap = some (c, mapSets (x.visible c) [],
    { x with recs := setMap x.recs c (mapOf x.recs c) }) := by
  rw [getMap_eq h.wf hc (h.lt c (by simp [hc])), ← h.ok c (by simp [hc])]

omit h hc in
theorem cget_visible (k : Val) : cget (canon k) (mapSets (x.visible c) []) = x.nearest c k := by
  rw [cget_mapSets, Ctx.visible, lastSet_flatMap, Ctx.nearest]
  simp [cget]

theorem get_eq (k : Val) : x.get k =
    ({ x with recs := setMap x.recs c (mapOf x.recs c) }, .val ((x.nearest c k).getD .undef)) := by
  simp only [Ctx.get, getMap_inv h hc, cget_visible]

theorem has_eq (k : Val) : x.has k =
    ({ x with recs := setMap x.recs c (mapOf x.recs c) }, .val (.bool (x.nearest c k).isSome)) := by
  simp only [Ctx.has, getMap_inv h hc, cget_visible]

theorem all_eq : x.all =
    ({ x with recs := setMap x.recs c (mapOf x.recs c) }, .map (mapSets (x.visible c) [])) := by
  simp only [Ctx.all, getMap_inv h hc]

theorem set_eq (k v : Val) : x.set k v =
    ({ x with recs := setMap x.recs c (cset (canon k) v (mapOf x.recs c))
              sets := x.sets ++ [(c, k, v)] }, .val v) := by
  simp only [Ctx.set, getMap_inv h hc, setMap_setMap, ← h.ok c (by simp [hc])]

end closed

theorem getMap_none {x : Ctx} (hc : x.cur = none) : x.getMap = none := by simp [Ctx.getMap, hc]

theorem acts_get {x : Ctx} (h : Inv x) (k : Val) : Acts x (x.get k).1 := by
  cases hc : x.cur with
  | none => simp only [Ctx.get, getMap_none hc]; exact .same
  | some c => rw [get_eq h hc]; exact .touch hc

theorem acts_has {x : Ctx} (h : Inv x) (k : Val) : Acts x (x.has k).1 := by
  cases hc : x.cur with
  | none => simp only [Ctx.has, getMap_none hc]; exact .same
  | some c => rw [has_eq h hc]; exact .touch hc

theorem acts_all {x : Ctx} (h : Inv x) : Acts x x.all.1 := by
  cases hc : x.cur with
  | none => simp only [Ctx.all, getMap_none hc]; exact .same
  | some c => rw [all_eq h hc]; exact .touch hc

theorem acts_set {x : Ctx} (h : Inv x) (k v : Val) : Acts x (x.set k v).1 := by
  cases hc : x.cur with
  | none => simp only [Ctx.set, getMap_none hc]; exact .same
  | some c => rw [set_eq h hc]; exact .sets hc k v

end SvelteRender.Pkg15Components06
