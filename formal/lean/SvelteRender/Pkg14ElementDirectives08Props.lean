/-
  Annex D.6 (SvelteRender), work package 14-element-directives-08: the props objects of components with
  attach tags (sec-createcomponentprops, sec-attach-component) and the merged objects of the elements
  (sec-attach-spread): their keys and values.

  * `getsOf T n`: which components have the attachment key of the attach tag `n` among their props: the one
    whose tag has the attach tag, and those whose tag has a spread of a view of the props object of such a
    component. `receives`: the same for an element.
  * `getP_host`: the merged object of an element has the value of the attach tag under its key exactly if the
    element `receives` it, whatever views the spreads on the way are (attach.component.spread,
    attach.component.unused).
-/
import SvelteRender.Pkg14ElementDirectives08

namespace SvelteRender.Pkg14ElementDirectives08

open SvelteCore
open SvelteRender.Integ (PKey getP)

section
variable {V H : Type} {W : World V H}

/-! ## Objects -/

theorem getP_nil (k : PKey) : getP ([] : Obj V) k = none := rfl

theorem getP_cons (p : PKey × PV V) (o : Obj V) (k : PKey) :
    getP (p :: o) k = if p.1 = k then some p.2 else getP o k := by
  unfold getP
  rw [List.find?_cons]
  by_cases h : p.1 = k <;> simp [h]

theorem getP_setP (o : Obj V) (k k' : PKey) (v : PV V) :
    getP (setP o k v) k' = if k = k' then some v else getP o k' := by
  induction o with
  | nil => simp only [setP, getP_cons]
  | cons p o ih =>
    unfold setP
    by_cases h : p.1 = k
    · rw [ite_eq_left h, getP_cons, getP_cons]
      by_cases h' : k = k'
      · simp [h']
      · simp only [h', ite_false]
        rw [ite_eq_right (by rw [h]; exact h')]
    · rw [ite_eq_right h, getP_cons, getP_cons, ih]
      by_cases h' : p.1 = k'
      · rw [ite_eq_left h', ite_eq_left h', ite_eq_right (fun h2 => h (h'.trans h2.symm))]
      · rw [ite_eq_right h', ite_eq_right h']

/-- The keys of an object are distinct. -/
def Keyed (o : Obj V) : Prop := (o.map (·.1)).Nodup

theorem mem_keys_setP {o : Obj V} {k k' : PKey} {v : PV V} :
    k' ∈ (setP o k v).map (·.1) ↔ k' = k ∨ k' ∈ o.map (·.1) := by
  induction o with
  | nil => simp [setP]
  | cons p o ih =>
    unfold setP
    by_cases h : p.1 = k
    · simp [h]
    · rw [ite_eq_right h, List.map_cons, List.mem_cons, ih, List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem keyed_setP {o : Obj V} {k : PKey} {v : PV V} (h : Keyed o) : Keyed (setP o k v) := by
  unfold Keyed at h ⊢
  induction o with
  | nil => simp [setP]
  | cons p o ih =>
    unfold setP
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hk : p.1 = k
    · rw [ite_eq_left hk, List.map_cons, List.nodup_cons, ← hk]; exact h
    · rw [ite_eq_right hk, List.map_cons, List.nodup_cons, mem_keys_setP]
      exact ⟨by rintro (h' | h'); exact hk h'; exact h.1 h', ih h.2⟩

theorem keyed_putAll {q : Obj V} : ∀ {o : Obj V}, Keyed o → Keyed (putAll o q) := by
  unfold putAll
  induction q with
  | nil => exact fun h => h
  | cons p q ih => exact fun h => ih (keyed_setP h)

theorem getP_none_iff {o : Obj V} {k : PKey} : getP o k = none ↔ k ∉ o.map (·.1) := by
  unfold getP
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp only [decide_eq_true_eq, List.mem_map, not_exists, not_and]

theorem getP_mem {o : Obj V} {k : PKey} {v : PV V} (h : getP o k = some v) : (k, v) ∈ o := by
  unfold getP at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨p, h1, h2⟩ := h
  have := List.find?_some h1
  simp only [decide_eq_true_eq] at this
  rw [← this, ← h2]
  exact List.mem_of_find?_eq_some h1

/-- A key that the copied object does not have keeps its value. -/
theorem getP_putAll_none {q : Obj V} {k : PKey} : ∀ {o : Obj V}, k ∉ q.map (·.1) →
    getP (putAll o q) k = getP o k := by
  unfold putAll
  induction q with
  | nil => exact fun _ => rfl
  | cons p q ih =>
    intro o h
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih h.2, getP_setP, ite_eq_right (fun h' => h.1 h'.symm)]

/-- Copying an object overrides the values of its keys. -/
theorem getP_putAll {q : Obj V} {k : PKey} : ∀ {o : Obj V}, Keyed q →
    getP (putAll o q) k = (getP q k).or (getP o k) := by
  induction q with
  | nil => intro o _; rfl
  | cons p q ih =>
    intro o h
    unfold Keyed at h
    rw [List.map_cons, List.nodup_cons] at h
    show getP (putAll (setP o p.1 p.2) q) k = _
    rw [ih h.2, getP_cons, getP_setP]
    by_cases hk : p.1 = k
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl, getP_none_iff.mpr h.1]
      rfl
    · rw [ite_eq_right hk, ite_eq_right hk]

/-- **A view of the props object has every Symbol key** (attach.component.spread): the excluded names are
    Strings (sec-createrestprops). -/
theorem getP_view (w : View) (P : Obj V) (k : Nat) : getP (viewOf w P) (.att k) = getP P (.att k) := by
  unfold viewOf
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨q, v⟩ := p
    cases q with
    | str s =>
      have hr : ∀ o : Obj V, getP ((.str s, v) :: o) (.att k) = getP o (.att k) :=
        fun o => by rw [getP_cons, ite_eq_right (by simp)]
      rw [hr, List.filter_cons]
      dsimp only
      split
      · rw [hr, ih]
      · exact ih
    | _ => rw [List.filter_cons_of_pos (by rfl), getP_cons, getP_cons, ih]

theorem keyed_view (w : View) {P : Obj V} (h : Keyed P) : Keyed (viewOf w P) :=
  (List.filter_sublist.map _).nodup h

theorem keyed_own (v : PV V) : Keyed (ownObj W v) := by
  cases v with
  | js v => exact keyed_putAll (by simp [Keyed])
  | wrap => simp [ownObj, Keyed]

theorem keyed_addPart {vals : Nat → PV V} {P o : Obj V} (p : Part Site) (h : Keyed o) :
    Keyed (addPart W vals P o p) := by
  cases p with
  | attr n s => exact keyed_setP h
  | view w => exact keyed_putAll h
  | obj s => exact keyed_putAll h

theorem keyed_addItem {vals : Nat → PV V} {b : Nat} {P o : Obj V} (p : CItem Site) (h : Keyed o) :
    Keyed (addItem W vals b P o p) := by
  cases p with
  | part p => exact keyed_addPart p h
  | attach s => exact keyed_setP h

theorem keyed_foldl {β : Type} {f : Obj V → β → Obj V} (hf : ∀ o a, Keyed o → Keyed (f o a)) :
    ∀ (l : List β) (o : Obj V), Keyed o → Keyed (l.foldl f o)
  | [], _, h => h
  | a :: l, o, h => keyed_foldl hf l _ (hf o a h)

theorem keyed_comp (vals : Nat → PV V) (b : Nat) (P : Obj V) (items : List (CItem Site)) :
    Keyed (compObj W vals b P items) :=
  keyed_foldl (fun _ p h => keyed_addItem p h) items [] (by simp [Keyed])

theorem keyed_host (vals : Nat → PV V) (P : Obj V) (parts : List (Part Site)) : Keyed (hostObj W vals P parts) :=
  keyed_foldl (fun _ p h => keyed_addPart p h) parts [] (by simp [Keyed])

/-! ## Which component has the key of an attach tag -/

/-- Whether the component that contains a tag has the key, given which components have it. -/
def at? (gs : List Bool) : Option Nat → Bool
  | none => false
  | some j => gs.getD j false

/-- Whether an item of a tag gives the key of the attach tag `n`: a spread of a view of the props object of the
    component that contains the tag, if that has it. -/
def Part.gives (has : Bool) : Part Site → Bool
  | .view _ => has
  | _ => false

/-- Whether an item of a component tag gives the key of the attach tag `n`. -/
def CItem.gives (n : Nat) (has : Bool) : CItem Site → Bool
  | .part p => p.gives has
  | .attach s => decide (s.n = n)

/-- Which components have the key of the attach tag `n` among their props. -/
def getsOf (n : Nat) (cs : List (Comp Site)) : List Bool :=
  cs.foldl (fun gs c => gs ++ [c.items.any (CItem.gives n (at? gs c.parent))]) []

/-- Whether the merged object of an element has the key of the attach tag `n`: the element has a spread of a
    view of the props object of a component that has it. -/
def receives (T : Tmpl Site) (n : Nat) (h : Host Site) : Bool :=
  h.parts.any (Part.gives (at? (getsOf n T.comps) (some h.owner)))

/-- The spread values of the program have no attachment key from `b` on: `createAttachmentKey` returns a new
    Symbol (sec-attachment-keys), so no value that the program made has it. -/
def OldKeys (W : World V H) (b : Nat) : Prop := ∀ v, ∀ p ∈ W.own v, ∀ k, p.1 = .att k → k < b

theorem own_new {b k : Nat} (hW : OldKeys W b) (hk : b ≤ k) (v : PV V) :
    PKey.att k ∉ (ownObj W v).map (·.1) := by
  rw [← getP_none_iff]
  cases v with
  | wrap => rfl
  | js v =>
    unfold ownObj
    rw [getP_putAll_none]
    · rfl
    · intro h
      rw [List.map_map, List.mem_map] at h
      obtain ⟨p, hp, he⟩ := h
      have := hW v p hp k he
      omega

theorem getP_addPart {vals : Nat → PV V} {P o : Obj V} {b k : Nat} {u : PV V} {has : Bool} (hW : OldKeys W b)
    (hk : b ≤ k) (hP : Keyed P) (hv : getP P (.att k) = if has then some u else none) (p : Part Site) :
    getP (addPart W vals P o p) (.att k) = if p.gives has then some u else getP o (.att k) := by
  cases p with
  | attr n s => unfold addPart; rw [getP_setP, ite_eq_right (by simp)]; rfl
  | obj s => unfold addPart; rw [getP_putAll_none (own_new hW hk _)]; rfl
  | view w =>
    unfold addPart Part.gives
    rw [getP_putAll (keyed_view w hP), getP_view, hv]
    cases has <;> rfl

theorem getP_addItem {vals : Nat → PV V} {P o : Obj V} {b0 b n : Nat} {has : Bool} (hW : OldKeys W b0)
    (hb : b0 ≤ b) (hP : Keyed P) (hv : getP P (.att (b + n)) = if has then some (vals n) else none) (p : CItem Site) :
    getP (addItem W vals b P o p) (.att (b + n)) = if p.gives n has then some (vals n) else getP o (.att (b + n)) := by
  cases p with
  | part p => exact getP_addPart hW (by omega) hP hv p
  | attach s =>
    unfold addItem CItem.gives
    rw [getP_setP]
    by_cases h : s.n = n
    · simp [h]
    · have : ¬ PKey.att (b + s.n) = .att (b + n) := by simp; omega
      simp [h]

theorem getP_foldl {β : Type} {f : Obj V → β → Obj V} {g : β → Bool} {k : PKey} {u : PV V}
    (hf : ∀ o a, getP (f o a) k = if g a then some u else getP o k) :
    ∀ (l : List β) (o : Obj V), getP (l.foldl f o) k = if l.any g then some u else getP o k
  | [], _ => rfl
  | a :: l, o => by
    rw [List.foldl_cons, getP_foldl hf l, hf, List.any_cons]
    cases g a <;> cases l.any g <;> rfl

/-- The props objects and `getsOf` agree. -/
theorem props_spec {vals : Nat → PV V} {b0 b : Nat} (n : Nat) (hW : OldKeys W b0) (hb : b0 ≤ b)
    (cs : List (Comp Site)) :
    (propsOf W vals b cs).length = cs.length ∧ (getsOf n cs).length = cs.length ∧
      ∀ j, Keyed (propsAt (propsOf W vals b cs) j) ∧ getP (propsAt (propsOf W vals b cs) j) (.att (b + n)) =
        if at? (getsOf n cs) j then some (vals n) else none := by
  unfold propsOf getsOf
  suffices ∀ (cs : List (Comp Site)) (ps : List (Obj V)) (gs : List Bool), ps.length = gs.length →
      (∀ j, Keyed (propsAt ps j) ∧ getP (propsAt ps j) (.att (b + n)) = if at? gs j then some (vals n) else none) →
      (cs.foldl (fun ps c => ps ++ [compObj W vals b (propsAt ps c.parent) c.items]) ps).length = ps.length + cs.length ∧
      (cs.foldl (fun gs c => gs ++ [c.items.any (CItem.gives n (at? gs c.parent))]) gs).length = gs.length + cs.length ∧
      ∀ j, Keyed (propsAt (cs.foldl (fun ps c => ps ++ [compObj W vals b (propsAt ps c.parent) c.items]) ps) j) ∧
        getP (propsAt (cs.foldl (fun ps c => ps ++ [compObj W vals b (propsAt ps c.parent) c.items]) ps) j) (.att (b + n)) =
          if at? (cs.foldl (fun gs c => gs ++ [c.items.any (CItem.gives n (at? gs c.parent))]) gs) j
          then some (vals n) else none by
    have h := this cs [] [] rfl (fun j => by cases j <;> exact ⟨by simp [Keyed, propsAt], rfl⟩)
    simpa using h
  intro cs
  induction cs with
  | nil => intro ps gs _ h; exact ⟨rfl, rfl, h⟩
  | cons c cs ih =>
    intro ps gs hl h
    have := ih (ps ++ [compObj W vals b (propsAt ps c.parent) c.items])
      (gs ++ [c.items.any (CItem.gives n (at? gs c.parent))]) (by simp [hl]) (by
        intro j
        cases j with
        | none => exact h none
        | some j =>
          show Keyed (List.getD _ j []) ∧ getP (List.getD _ j []) _ = if List.getD _ j false then _ else _
          rcases Nat.lt_trichotomy j ps.length with hj | hj | hj
          · have e : ∀ {β : Type} (l l' : List β) (d : β), j < l.length → (l ++ l').getD j d = l.getD j d := by
              intro β l l' d hl'
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl', ← List.getD_eq_getElem?_getD]
            rw [e _ _ _ hj, e _ _ _ (by omega)]
            exact h (some j)
          · have hj' : j = gs.length := hj.trans hl
            have e1 : (ps ++ [compObj W vals b (propsAt ps c.parent) c.items]).getD j [] =
                compObj W vals b (propsAt ps c.parent) c.items := by
              rw [hj, List.getD_eq_getElem?_getD]; simp
            have e2 : (gs ++ [c.items.any (CItem.gives n (at? gs c.parent))]).getD j false =
                c.items.any (CItem.gives n (at? gs c.parent)) := by
              rw [hj', List.getD_eq_getElem?_getD]; simp
            rw [e1, e2]
            refine ⟨keyed_comp _ _ _ _, ?_⟩
            unfold compObj
            rw [getP_foldl (g := CItem.gives n (at? gs c.parent)) (u := vals n)
              (fun o a => getP_addItem hW hb (h c.parent).1 (h c.parent).2 a)]
            rfl
          · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
              List.getElem?_eq_none (by simp; omega)]
            exact ⟨by simp [Keyed], rfl⟩)
    refine ⟨?_, ?_, this.2.2⟩
    · rw [List.foldl_cons, this.1]; simp; omega
    · rw [List.foldl_cons, this.2.1]; simp; omega

/-- **The merged object of an element has an attachment exactly if the element receives it**, with the value of
    the attach tag (attach.component.spread, attach.component.unused). -/
theorem getP_host {vals : Nat → PV V} {b0 b : Nat} (n : Nat) (hW : OldKeys W b0) (hb : b0 ≤ b) (T : Tmpl Site)
    (h : Host Site) :
    getP (hostObj W vals (propsAt (propsOf W vals b T.comps) (some h.owner)) h.parts) (.att (b + n)) =
      if receives T n h then some (vals n) else none := by
  have hp := (props_spec (vals := vals) n hW hb T.comps).2.2 (some h.owner)
  unfold hostObj receives
  rw [getP_foldl (g := Part.gives (at? (getsOf n T.comps) (some h.owner))) (u := vals n)
    (fun o a => getP_addPart hW (by omega) hp.1 hp.2 a)]
  rfl

/-! ## `Object.keys` -/

theorem objectKeys_setP_att (o : Obj V) (k : Nat) (v : PV V) : objectKeys (setP o (.att k) v) = objectKeys o := by
  unfold objectKeys
  induction o with
  | nil => rfl
  | cons p o ih =>
    unfold setP
    by_cases h : p.1 = .att k
    · rw [ite_eq_left h, List.filterMap_cons, List.filterMap_cons, h]
    · rw [ite_eq_right h, List.filterMap_cons, List.filterMap_cons, ih]

theorem objectKeys_setP_congr {o o' : Obj V} (h : objectKeys o = objectKeys o') (k : PKey) (v v' : PV V) :
    objectKeys (setP o k v) = objectKeys (setP o' k v') := by
  have key : ∀ (o : Obj V) (s : String) (v : PV V), objectKeys (setP o (.str s) v) =
      if s ∈ objectKeys o then objectKeys o else objectKeys o ++ [s] := by
    intro o s v
    induction o with
    | nil => rfl
    | cons p o ih =>
      unfold setP
      by_cases hp : p.1 = .str s
      · rw [ite_eq_left hp]
        simp [objectKeys, hp]
      · rw [ite_eq_right hp]
        obtain ⟨q, w⟩ := p
        have hc : ∀ o : Obj V, objectKeys ((q, w) :: o) = (match q with | .str t => [t] | _ => []) ++ objectKeys o := by
          intro o; cases q <;> rfl
        rw [hc, hc, ih]
        cases q with
        | str t =>
          have : ¬ s = t := by rintro rfl; exact hp rfl
          by_cases hs : s ∈ objectKeys o <;> simp [hs, this]
        | _ => simp
  have nos : ∀ (o : Obj V) (v : PV V), (∀ s, k ≠ .str s) → objectKeys (setP o k v) = objectKeys o := by
    intro o v hk
    unfold objectKeys
    induction o with
    | nil => cases k <;> first | rfl | exact absurd rfl (hk _)
    | cons p o ih =>
      unfold setP
      by_cases h : p.1 = k
      · rw [ite_eq_left h, List.filterMap_cons, List.filterMap_cons, h]
      · rw [ite_eq_right h, List.filterMap_cons, List.filterMap_cons, ih]
  cases k with
  | str s => rw [key, key, h]
  | att n => rw [nos _ _ (by simp), nos _ _ (by simp), h]
  | sym n => rw [nos _ _ (by simp), nos _ _ (by simp), h]

theorem objectKeys_putAll_congr (q : Obj V) : ∀ {o o' : Obj V}, objectKeys o = objectKeys o' →
    objectKeys (putAll o q) = objectKeys (putAll o' q) := by
  unfold putAll
  induction q with
  | nil => exact fun h => h
  | cons p q ih => exact fun h => ih (objectKeys_setP_congr h p.1 p.2 p.2)

/-- Whether an item is an attach tag. -/
def CItem.isAttach {α : Type} : CItem α → Bool
  | .attach _ => true
  | _ => false

/-- **`Object.keys` of the props object does not list the attachment keys** (attach.component.prop): it is that
    of the props object of the same tag without its attach tags. -/
theorem objectKeys_comp (vals : Nat → PV V) (b : Nat) (P : Obj V) (items : List (CItem Site)) :
    objectKeys (compObj W vals b P items) = objectKeys (compObj W vals b P (items.filter (fun i => !i.isAttach))) := by
  unfold compObj
  suffices ∀ (o o' : Obj V), objectKeys o = objectKeys o' →
      objectKeys (items.foldl (addItem W vals b P) o) =
        objectKeys ((items.filter (fun i => !i.isAttach)).foldl (addItem W vals b P) o') from this [] [] rfl
  induction items with
  | nil => exact fun _ _ h => h
  | cons i items ih =>
    intro o o' h
    cases i with
    | attach s =>
      rw [List.filter_cons_of_neg (by simp [CItem.isAttach])]
      exact ih _ _ ((objectKeys_setP_att _ _ _).trans h)
    | part p =>
      rw [List.filter_cons_of_pos (by rfl)]
      refine ih _ _ ?_
      cases p with
      | attr n s => exact objectKeys_setP_congr h _ _ _
      | view w => exact objectKeys_putAll_congr _ h
      | obj s => exact objectKeys_putAll_congr _ h

/-! ## The numbers of the expressions -/

/-- What numbering a list gives: the numbers are `n, n + 1, …` in order. -/
theorem numList_sites {α β : Type} {f : Nat → α → β × Nat} {g : β → List Site}
    (hf : ∀ n a, n ≤ (f n a).2 ∧ (g (f n a).1).map (·.n) = List.range' n ((f n a).2 - n)) :
    ∀ (l : List α) (n : Nat), n ≤ (numList f n l).2 ∧
      ((numList f n l).1.flatMap g).map (·.n) = List.range' n ((numList f n l).2 - n)
  | [], n => by simp [numList]
  | a :: l, n => by
    have h1 := hf n a
    have h2 := numList_sites hf l (f n a).2
    refine ⟨Nat.le_trans h1.1 h2.1, ?_⟩
    show ((_ :: (numList f (f n a).2 l).1).flatMap g).map (·.n) = List.range' n ((numList f (f n a).2 l).2 - n)
    rw [List.flatMap_cons, List.map_append, h1.2, h2.2]
    have e : (numList f (f n a).2 l).2 - n = ((f n a).2 - n) + ((numList f (f n a).2 l).2 - (f n a).2) := by omega
    rw [e, ← List.range'_append_1]
    congr 2
    omega

theorem number_sites (T : Tmpl Js) : (number T).1.sites.map (·.n) = List.range' 0 (number T).2 := by
  have hp : ∀ (n : Nat) (p : Part Js), n ≤ (numPart n p).2 ∧
      ((numPart n p).1.sites).map (·.n) = List.range' n ((numPart n p).2 - n) := by
    intro n p
    cases p <;> simp [numPart, Part.sites]
  have hi : ∀ (n : Nat) (p : CItem Js), n ≤ (numItem n p).2 ∧
      ((numItem n p).1.sites).map (·.n) = List.range' n ((numItem n p).2 - n) := by
    intro n p
    cases p with
    | part p => exact hp n p
    | attach e => simp [numItem, CItem.sites]
  have hc := numList_sites (f := numComp) (g := fun c => c.items.flatMap CItem.sites)
    (fun n c => numList_sites hi c.items n) T.comps 0
  have hh := numList_sites (f := numHost) (g := fun h => h.parts.flatMap Part.sites)
    (fun n c => numList_sites hp c.parts n) T.hosts (numList numComp 0 T.comps).2
  show ((numList numComp 0 T.comps).1.flatMap _ ++ (numList numHost (numList numComp 0 T.comps).2 T.hosts).1.flatMap _).map
    (fun s : Site => s.n) = List.range' 0 (numList numHost (numList numComp 0 T.comps).2 T.hosts).2
  rw [List.map_append, hc.2, hh.2]
  have e : (numList numHost (numList numComp 0 T.comps).2 T.hosts).2 = ((numList numComp 0 T.comps).2 - 0) +
      ((numList numHost (numList numComp 0 T.comps).2 T.hosts).2 - (numList numComp 0 T.comps).2) := by omega
  conv => rhs; rw [e, ← List.range'_append_1]
  simp

/-- Two expressions of an instance have different numbers, and so two attach tags have different keys
    (attach.component.prop). -/
theorem number_nodup (T : Tmpl Js) : ((number T).1.sites.map (·.n)).Nodup := by
  rw [number_sites]; exact List.nodup_range'

theorem number_lt (T : Tmpl Js) {s : Site} (h : s ∈ (number T).1.sites) : s.n < (number T).2 := by
  have : s.n ∈ List.range' 0 (number T).2 := by rw [← number_sites]; exact List.mem_map.mpr ⟨s, h, rfl⟩
  simpa [List.mem_range'_1] using this

end

end SvelteRender.Pkg14ElementDirectives08
