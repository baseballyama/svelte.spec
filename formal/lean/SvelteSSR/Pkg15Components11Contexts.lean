/-
  Annex D.7 (SvelteSSR), package 15-components-11: two states of the component contexts that look alike from
  the context that is current (`CSim`). One of them can have any other contexts besides; the context functions
  and new contexts keep the relation and give equal results (context.mount-option, component.function.wrapper).
  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg15Components11

namespace SvelteSSR.Pkg15Components11

open SvelteRender.Pkg15Components06
open SvelteRender.Comp (CMap cset cget)

/-! ## The map of a context -/

/-- GetContextMap step by step (sec-getcontextmap): the own map of a context, or else what its parent sees. -/
theorem mapOf_eq {recs : List Rec} (hw : WF recs) {c : Nat} {r : Rec} (h : recs[c]? = some r) :
    mapOf recs c = match r.map with
      | some m => m
      | none => match r.parent with
        | none => []
        | some p => mapOf recs p := by
  simp only [mapOf, nearF, h]
  cases r.map with
  | some m => rfl
  | none =>
    cases hp : r.parent with
    | none => cases c <;> rfl
    | some p => exact nearF_congr hw c (p + 1) p (hw c r h p hp) (by omega) (fun _ _ => rfl)

theorem mapOf_none {recs : List Rec} {c : Nat} (h : recs[c]? = none) : mapOf recs c = [] := by
  simp [mapOf, nearF, h]

theorem mapOf_setMap {recs : List Rec} {c : Nat} (h : c < recs.length) (m : CMap Val Val) :
    mapOf (setMap recs c m) c = m := by
  simp [mapOf, nearF, setMap_get, List.getElem?_eq_getElem h]

theorem mapOf_setMap_gt {recs : List Rec} (hw : WF recs) {c d : Nat} (h : c < d) (m : CMap Val Val) :
    mapOf (setMap recs d m) c = mapOf recs c :=
  mapOf_congr hw c fun i hi => by rw [setMap_get, ite_eq_right (by omega)]

theorem mapOf_append {recs : List Rec} (hw : WF recs) {c : Nat} (h : c < recs.length) (rs : List Rec) :
    mapOf (recs ++ rs) c = mapOf recs c :=
  mapOf_congr hw c fun i hi => by rw [List.getElem?_append_left (by omega)]

theorem setMap_length (recs : List Rec) (c : Nat) (m : CMap Val Val) : (setMap recs c m).length = recs.length := by
  simp [setMap]

theorem wf_setMap {recs : List Rec} (hw : WF recs) (c : Nat) (m : CMap Val Val) : WF (setMap recs c m) :=
  wf_congr hw fun i => setMap_gp recs c i m

theorem wf_append {recs : List Rec} (hw : WF recs) (r : Rec) (hr : ∀ p, r.parent = some p → p < recs.length) :
    WF (recs ++ [r]) := by
  intro i r' h p hp
  by_cases hi : i < recs.length
  · rw [List.getElem?_append_left hi] at h; exact hw i r' h p hp
  · rw [List.getElem?_append_right (by omega)] at h
    have : i - recs.length = 0 := by
      have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
    rw [this] at h
    cases h
    have := hr p hp
    omega

/-- A state of the component contexts that a program can reach: parents are older than their children, and the
    current context exists (sec-component-context-record). -/
structure Good (x : Ctx) : Prop where
  wf : WF x.recs
  lt : ∀ c, x.cur = some c → c < x.recs.length

/-- What the current component context sees: the entries of its context map (sec-getcontextmap), or that there is
    no component context. -/
def view (x : Ctx) : Option (CMap Val Val) := x.cur.map (mapOf x.recs)

/-! ## The relation -/

/-- The number in the larger state of the context with the number `j`: 0 is the context `c`, and the
    others come after the first `N` + 1. -/
def idx (c N j : Nat) : Nat := if j = 0 then c else N + j

/-- The contexts `y` are those of `x` as far as code in the current context can see: context 0 of `y` is
    the context `c` of `x` and sees the same entries, and the later ones have equal maps and corresponding
    parents. Nothing is said about the other contexts of `x`. -/
structure CSim (c N : Nat) (x y : Ctx) : Prop where
  wx : WF x.recs
  wy : WF y.recs
  len : x.recs.length = N + y.recs.length
  le : c ≤ N
  emp : y.recs.length = 0 → c = N
  cur : x.cur = y.cur.map (idx c N)
  lt : ∀ j, y.cur = some j → j < y.recs.length
  root : mapOf x.recs c = mapOf y.recs 0
  rest : ∀ j r', 0 < j → y.recs[j]? = some r' →
    ∃ r, x.recs[N + j]? = some r ∧ r.map = r'.map ∧ r.parent = r'.parent.map (idx c N)

variable {c N : Nat} {x y : Ctx}

theorem CSim.idx_lt (h : CSim c N x y) {j : Nat} (hj : j < y.recs.length) : idx c N j < x.recs.length := by
  have := h.len; have := h.le
  simp only [idx]; split <;> omega

theorem CSim.idx_ne (h : CSim c N x y) {i j : Nat} (hij : i ≠ j) : idx c N i ≠ idx c N j := by
  have := h.le
  simp only [idx]; split <;> split <;> omega

theorem CSim.good (h : CSim c N x y) : Good x where
  wf := h.wx
  lt := fun d hd => by
    rw [h.cur] at hd
    cases hc : y.cur with
    | none => rw [hc] at hd; cases hd
    | some j => rw [hc] at hd; cases hd; exact h.idx_lt (h.lt j hc)

/-- Corresponding contexts see the same entries. -/
theorem CSim.mapOf (h : CSim c N x y) : ∀ (n j : Nat), j ≤ n → j < y.recs.length →
    SvelteRender.Pkg15Components06.mapOf x.recs (idx c N j) = SvelteRender.Pkg15Components06.mapOf y.recs j := by
  intro n
  induction n with
  | zero =>
    intro j hj _
    have : j = 0 := by omega
    subst this
    exact h.root
  | succ n ih =>
    intro j hj hl
    by_cases h0 : j = 0
    · subst h0; exact h.root
    obtain ⟨r, h1, h2, h3⟩ := h.rest j _ (by omega) (List.getElem?_eq_getElem hl)
    have hi : idx c N j = N + j := by simp [idx, h0]
    rw [hi, mapOf_eq h.wx h1, mapOf_eq h.wy (List.getElem?_eq_getElem hl), h2, h3]
    cases y.recs[j].map with
    | some m => rfl
    | none =>
      cases hp : y.recs[j].parent with
      | none => rfl
      | some p =>
        have := h.wy j _ (List.getElem?_eq_getElem hl) p hp
        exact ih p (by omega) (by omega)

/-- [[Contexts]] of corresponding contexts is set to the same map. -/
theorem CSim.setMap (h : CSim c N x y) {j : Nat} (hj : j < y.recs.length) (m : CMap Val Val) (x' y' : Ctx)
    (hx : x'.recs = SvelteRender.Pkg15Components06.setMap x.recs (idx c N j) m) (hy : y'.recs = SvelteRender.Pkg15Components06.setMap y.recs j m)
    (hcx : x'.cur = x.cur) (hcy : y'.cur = y.cur) : CSim c N x' y' := by
  have hlx := setMap_length x.recs (idx c N j) m
  have hly := setMap_length y.recs j m
  refine ⟨?_, ?_, ?_, h.le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]; exact wf_setMap h.wx _ _
  · rw [hy]; exact wf_setMap h.wy _ _
  · rw [hx, hy, hlx, hly]; exact h.len
  · rw [hy, hly]; exact h.emp
  · rw [hcx, hcy]; exact h.cur
  · rw [hcy, hy, hly]; exact h.lt
  · rw [hx, hy]
    by_cases h0 : j = 0
    · subst h0
      rw [mapOf_setMap hj]
      exact mapOf_setMap (h.idx_lt hj) m
    · have hi : idx c N j = N + j := by simp [idx, h0]
      have := h.le
      rw [hi, mapOf_setMap_gt h.wx (by omega), mapOf_setMap_gt h.wy (by omega)]
      exact h.root
  · intro i r' hi hr
    rw [hy, setMap_get] at hr
    rw [hx, setMap_get]
    have hii : idx c N i = N + i := by simp [idx, Nat.ne_of_gt hi]
    by_cases hij : j = i
    · subst hij
      rw [ite_eq_left rfl] at hr
      rw [ite_eq_left hii]
      cases h1 : y.recs[j]? with
      | none => rw [h1] at hr; cases hr
      | some r0 =>
        rw [h1] at hr; cases hr
        obtain ⟨r, h2, -, h4⟩ := h.rest j r0 hi h1
        exact ⟨{ r with map := some m }, by rw [h2]; rfl, rfl, h4⟩
    · rw [ite_eq_right hij] at hr
      rw [ite_eq_right (by rw [← hii]; exact h.idx_ne hij)]
      exact h.rest i r' hi hr

/-- GetContextMap gives the same map (sec-getcontextmap), or fails in both. -/
theorem CSim.getMap (h : CSim c N x y) :
    (y.cur = none ∧ x.getMap = none ∧ y.getMap = none) ∨
    ∃ j m, y.cur = some j ∧ j < y.recs.length ∧
      x.getMap = some (idx c N j, m, { x with recs := SvelteRender.Pkg15Components06.setMap x.recs (idx c N j) m }) ∧
      y.getMap = some (j, m, { y with recs := SvelteRender.Pkg15Components06.setMap y.recs j m }) := by
  rcases Option.eq_none_or_eq_some y.cur with hc | ⟨j, hc⟩
  · refine .inl ⟨hc, getMap_none ?_, getMap_none hc⟩
    rw [h.cur, hc]; rfl
  · have hj := h.lt j hc
    have hx : x.cur = some (idx c N j) := by rw [h.cur, hc]; rfl
    refine .inr ⟨j, _, hc, hj, ?_, getMap_eq h.wy hc hj⟩
    rw [getMap_eq h.wx hx (h.idx_lt hj), h.mapOf j j (Nat.le_refl _) hj]

/-- `getContext` (sec-getcontext). -/
theorem CSim.get (h : CSim c N x y) (k : Val) : (x.get k).2 = (y.get k).2 ∧ CSim c N (x.get k).1 (y.get k).1 := by
  rcases h.getMap with ⟨-, h1, h2⟩ | ⟨j, m, -, hj, h1, h2⟩ <;> simp only [Ctx.get, h1, h2]
  · exact ⟨trivial, h⟩
  · exact ⟨trivial, h.setMap hj m _ _ rfl rfl rfl rfl⟩

/-- `hasContext` (sec-hascontext). -/
theorem CSim.has (h : CSim c N x y) (k : Val) : (x.has k).2 = (y.has k).2 ∧ CSim c N (x.has k).1 (y.has k).1 := by
  rcases h.getMap with ⟨-, h1, h2⟩ | ⟨j, m, -, hj, h1, h2⟩ <;> simp only [Ctx.has, h1, h2]
  · exact ⟨trivial, h⟩
  · exact ⟨trivial, h.setMap hj m _ _ rfl rfl rfl rfl⟩

/-- `getAllContexts` (sec-getallcontexts). -/
theorem CSim.all (h : CSim c N x y) : x.all.2 = y.all.2 ∧ CSim c N x.all.1 y.all.1 := by
  rcases h.getMap with ⟨-, h1, h2⟩ | ⟨j, m, -, hj, h1, h2⟩ <;> simp only [Ctx.all, h1, h2]
  · exact ⟨trivial, h⟩
  · exact ⟨trivial, h.setMap hj m _ _ rfl rfl rfl rfl⟩

/-- `setContext` (sec-setcontext). -/
theorem CSim.set (h : CSim c N x y) (k v : Val) : CSim c N (x.set k v).1 (y.set k v).1 := by
  rcases h.getMap with ⟨-, h1, h2⟩ | ⟨j, m, -, hj, h1, h2⟩ <;> simp only [Ctx.set, h1, h2]
  · exact h
  · exact h.setMap hj (cset (canon k) v m) _ _ (setMap_setMap _ _ _ _) (setMap_setMap _ _ _ _) rfl rfl

/-- Another context becomes current in both. -/
theorem CSim.cur' (h : CSim c N x y) (d : Option Nat) (hd : ∀ j, d = some j → j < y.recs.length) :
    CSim c N { x with cur := d.map (idx c N) } { y with cur := d } :=
  ⟨h.wx, h.wy, h.len, h.le, h.emp, rfl, hd, h.root, h.rest⟩

/-- A new component context (sec-instantiatecomponent steps 1-3, sec-mount step 2.b). -/
theorem CSim.enter (h : CSim c N x y) (d : Option Nat) (hd : ∀ j, d = some j → j < y.recs.length)
    (g : Option (List (Val × Val))) :
    CSim c N (Pkg15Components11.enter x (d.map (idx c N)) g) (Pkg15Components11.enter y d g) := by
  have hl := h.len
  have hle := h.le
  have hp : ∀ p, d.map (idx c N) = some p → p < x.recs.length := by
    intro p hp
    cases d with
    | none => cases hp
    | some j => cases hp; exact h.idx_lt (hd j rfl)
  refine ⟨wf_append h.wx _ hp, wf_append h.wy _ hd, by simp [Pkg15Components11.enter]; omega, h.le,
    fun he => by simp [Pkg15Components11.enter] at he, ?_, ?_, ?_, ?_⟩
  · simp only [Pkg15Components11.enter, Option.map_some, idx, Option.some.injEq]
    split
    · next h0 => have := h.emp h0; omega
    · exact hl
  · intro j hj
    simp only [Pkg15Components11.enter, Option.some.injEq] at hj
    simp [Pkg15Components11.enter, ← hj]
  · by_cases h0 : y.recs.length = 0
    · have hc := h.emp h0
      have hcl : c = x.recs.length := by omega
      have hn : d = none := by
        cases d with
        | none => rfl
        | some j => have := hd j rfl; omega
      subst hn
      have h1 : (Pkg15Components11.enter x (none : Option Nat) g).recs[c]? =
          some ⟨g, none, g.map fun es => mapSets es []⟩ := by
        simp [Pkg15Components11.enter, hcl]
      have h2 : (Pkg15Components11.enter y (none : Option Nat) g).recs[0]? =
          some ⟨g, none, g.map fun es => mapSets es []⟩ := by
        have : y.recs = [] := List.length_eq_zero_iff.mp h0
        simp [Pkg15Components11.enter, this]
      have w1 : WF (Pkg15Components11.enter x (none : Option Nat) g).recs := wf_append h.wx _ (by simp)
      have w2 : WF (Pkg15Components11.enter y (none : Option Nat) g).recs := wf_append h.wy _ (by simp)
      rw [Option.map_none, mapOf_eq w1 h1, mapOf_eq w2 h2]
    · simp only [Pkg15Components11.enter]
      rw [mapOf_append h.wx (by omega), mapOf_append h.wy (by omega)]
      exact h.root
  · intro j r' hj hr
    simp only [Pkg15Components11.enter] at hr ⊢
    by_cases hjl : j < y.recs.length
    · rw [List.getElem?_append_left hjl] at hr
      rw [List.getElem?_append_left (by omega)]
      exact h.rest j r' hj hr
    · have hjj : j = y.recs.length := by
        have := (List.getElem?_eq_some_iff.mp hr).1; simp at this; omega
      subst hjj
      simp at hr
      subst hr
      refine ⟨⟨g, d.map (idx c N), g.map fun es => mapSets es []⟩, ?_, rfl, rfl⟩
      rw [← hl]; simp

/-- The smallest state with a given view. -/
def ofView : Option (CMap Val Val) → Ctx
  | none => ⟨[], none, [], []⟩
  | some m => ⟨[⟨none, none, some m⟩], some 0, [], []⟩

/-- Every state that a program can reach looks like the smallest state with its view. -/
theorem sim_ofView (x : Ctx) (h : Good x) : ∃ c N, CSim c N x (ofView (view x)) := by
  cases hc : x.cur with
  | none =>
    refine ⟨x.recs.length, x.recs.length, h.wf, ?_, ?_, Nat.le_refl _, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      <;> simp only [view, hc, Option.map_none, ofView]
    · intro i r hr; simp at hr
    · simp
    · intro j hj; cases hj
    · rw [mapOf_none (by simp), mapOf_none (by simp)]
    · intro j r' _ hr; simp at hr
  | some c =>
    have hl := h.lt c hc
    refine ⟨c, x.recs.length - 1, h.wf, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
      <;> simp only [view, hc, Option.map_some, ofView]
    · intro i r hr p hp
      have : i = 0 := by have := (List.getElem?_eq_some_iff.mp hr).1; simp at this; omega
      subst this; cases hr; cases hp
    · simp; omega
    · simp
    · simp [idx]
    · intro j hj; cases hj; simp
    · simp [SvelteRender.Pkg15Components06.mapOf, nearF]
    · intro j r' hj hr
      have := (List.getElem?_eq_some_iff.mp hr).1; simp at this; omega

end SvelteSSR.Pkg15Components11
