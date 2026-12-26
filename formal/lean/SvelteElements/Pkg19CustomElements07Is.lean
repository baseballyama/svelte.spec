/-
  Annex D.12 (SvelteElements), package "19-custom-elements-07": an `is` attribute whose value is an expression
  (ce.data.is-attribute).

  In `Pkg19CustomElements07.lean` the `is` attribute is a text. An `is` attribute with another value is applied
  with SetCustomElementData like the other attributes, in source order, so the key of the later calls is the
  value that it has then, and it can change, be removed, or be missing while the attributes before it are applied.
  The element does not become a customized built-in element (sec-annex-e, markup.element.is-static).

  * `setDyn`: `setData` with the key that the content attribute `is` gives at that time;
  * `dyn_is`: after any sequence of calls for any attributes, `is` included, and of definitions of classes, one
    more call uses the key that the last value of `is` gives, and does what the requirements ask for it.
-/
import SvelteElements.Pkg19CustomElements07Reqs

namespace SvelteElements.Pkg19CustomElements07

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

set_option linter.unusedSectionVars false

variable {V U : Type}

/-- The element with the `is` attribute that it has now, for the key (sec-setcustomelementdata step 2). -/
def El.keyed (el : El V U) : El V U := el.tag { el.src with is := getAttr "is" el.attrs }

/-- SetCustomElementData (`setData`) on an element whose `is` attribute is not a text: the key is that of the
    content attribute. The start tag of the element, which decides the class that applies to it, stays. -/
def setDyn (W : World V) (S : St V U) (x : Nat) (n : String) (v : V) : St V U :=
  match S.els x with
  | none => S
  | some el =>
    let S' := setData W (S.put x el.keyed) x n v
    { S' with els := fun y => if y = x then (S'.els y).map (El.tag el.src) else S'.els y }

/-- What happens to the element: a call of SetCustomElementData for an attribute, or a definition of a class. -/
inductive DOp (V : Type) where
  | call (n : String) (v : V)
  | define (d : Def V)

section
variable [DecidableEq V] [DecidableEq U]

/-- One operation on the element `x`. -/
def dstep (W : World V) (x : Nat) (S : St V U) : DOp V → St V U
  | .call n v => setDyn W S x n v
  | .define d => step W S (.define d)

/-- The page after the creation of the element `x`, before its attributes are applied: `t` is its start tag
    without the `is` attribute. -/
structure Fresh (S : St V U) (x : Nat) (t : TEl V U) : Prop where
  seen : ∀ k ∈ S.seen, registered S.reg k = true
  el : ∃ el, S.els x = some el ∧ el.src = t ∧ el.last = [] ∧ el.attrs = []
  calls : ∀ n, calls x n S.trace = []
  asg : ∀ n, assigned x n S.trace = []

/-- What holds after a sequence of operations. `N` is the names of the attributes. -/
structure DInv (W : World V) (N : List String) (x : Nat) (t : TEl V U) (S : St V U) : Prop where
  seen : ∀ k ∈ S.seen, registered S.reg k = true
  el : ∃ el, S.els x = some el ∧ el.src = t ∧
    (∀ n, getAttr n el.last = attrAfter W.D (Pkg19CustomElements07.calls x n S.trace)) ∧
    ∀ n ∈ N, getAttr (lower n) el.attrs = attrAfter W.D (Pkg19CustomElements07.calls x n S.trace)

theorem lower_is : lower "is" = "is" := by decide +kernel

/-- One call on an element whose attributes are those of the calls before it. -/
theorem dyn_call {W : World V} {N : List String} {x : Nat} {t : TEl V U} {S : St V U}
    (hN : ∀ a ∈ N, ∀ b ∈ N, lower a = lower b → a = b) (hi : "is" ∈ N) (h : DInv W N x t S)
    {n : String} (hn : n ∈ N) (v : V) :
    let S' := setDyn W S x n v
    let k := ceKey t.name (attrAfter W.D (calls x "is" S.trace))
    DInv W N x t S' ∧ S'.reg = S.reg ∧ ∃ el el', S.els x = some el ∧ S'.els x = some el' ∧
      let c : Call V := ⟨v, registered S.reg k, el.setterNames.contains n⟩
      (∀ m, calls x m S'.trace = calls x m S.trace ++ if m = n then [c] else []) ∧
      (∀ m, assigned x m S'.trace = assigned x m S.trace ++ if m = n ∧ c.toProp W.D = true then [v] else []) ∧
      getAttr (lower n) el'.attrs =
        if c.toProp W.D = true then getAttr (lower n) el.attrs else attrOf W.D v := by
  obtain ⟨el, hx, hsrc, hl, ha⟩ := h.el
  have hkey : el.keyed.src.key = ceKey t.name (attrAfter W.D (calls x "is" S.trace)) := by
    have := ha "is" hi
    rw [lower_is] at this
    simp only [El.keyed, El.tag, TEl.key, this, hsrc]
  obtain ⟨el', T, seen', he, hs', hact⟩ := setData_spec W (S.put x el.keyed) x n v el.keyed
    (by simp [St.put]) h.seen
  simp only
  rw [← hkey]
  have hset : el.keyed.setterNames = el.setterNames := rfl
  have hlast : el.keyed.last = el.last := rfl
  have hattrs : el.keyed.attrs = el.attrs := rfl
  have hreg : (S.put x el.keyed).reg = S.reg := rfl
  have htr : (S.put x el.keyed).trace = S.trace := rfl
  rw [hreg, hset, htr] at he
  rw [hreg, hset] at hact
  unfold setDyn
  simp only [hx, he]
  generalize hc : (⟨v, registered S.reg el.keyed.src.key, el.setterNames.contains n⟩ : Call V) = c at hact ⊢
  have hcv : c.val = v := by rw [← hc]
  have hT : ∀ m, calls x m T = [] := by
    intro m
    cases hp : c.toProp W.D with
    | true =>
      obtain ⟨⟨T', rfl, hw⟩, _⟩ := hact.prop hp
      show calls x m T' = []
      exact calls_quiet x m T' fun e he => (hw e he).quiet
    | false => exact calls_quiet x m T fun e he => ((hact.noProp hp).1 e he).quiet
  have hcalls : ∀ m, calls x m (S.trace ++ .call x n v (registered S.reg el.keyed.src.key)
      (el.setterNames.contains n) :: T) = calls x m S.trace ++ if m = n then [c] else [] := by
    intro m
    rw [calls_append]
    congr 1
    show List.filterMap _ _ = _
    rw [List.filterMap_cons]
    by_cases hy : n = m
    · subst hy
      simp only [and_self, ↓reduceIte, hc]
      exact congrArg _ (hT n)
    · simp only [hy, and_false, ↓reduceIte, Ne.symm hy]
      exact hT m
  have hasg : ∀ m, assigned x m (S.trace ++ .call x n v (registered S.reg el.keyed.src.key)
      (el.setterNames.contains n) :: T) =
        assigned x m S.trace ++ if m = n ∧ c.toProp W.D = true then [v] else [] := by
    intro m
    rw [assigned_append]
    congr 1
    show assigned x m T = _
    cases hp : c.toProp W.D with
    | true =>
      obtain ⟨⟨T', rfl, hw⟩, _⟩ := hact.prop hp
      have hq := assigned_quiet x m T' fun e he => (hw e he).quiet
      show List.filterMap _ _ = _
      rw [List.filterMap_cons]
      by_cases hy : n = m
      · subst hy; simp only [and_self, ↓reduceIte]; exact congrArg _ hq
      · simp only [hy, and_false, ↓reduceIte, Ne.symm hy, false_and]; exact hq
    | false =>
      simp only [Bool.false_eq_true, and_false, ↓reduceIte]
      exact assigned_quiet x m T fun e he => ((hact.noProp hp).1 e he).quiet
  have hattr : getAttr (lower n) el'.attrs =
      if c.toProp W.D = true then getAttr (lower n) el.attrs else attrOf W.D v := by
    cases hp : c.toProp W.D with
    | true => rw [(hact.prop hp).2.1, hattrs]; rfl
    | false =>
      exact (hact.noProp hp).2.2.2.2.2 (by rw [hattrs, hlast, ha n hn, hl n])
  refine ⟨⟨hs', el'.tag el.src, by simp [upd], hsrc, ?_, ?_⟩, trivial, el, el'.tag el.src, rfl, by simp [upd],
    fun m => by rw [hc]; exact hcalls m, fun m => by rw [hc]; exact hasg m, by rw [hc]; exact hattr⟩
  · intro m
    show getAttr m el'.last = _
    simp only
    rw [hcalls]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      rw [attrAfter_snoc]
      cases hp : c.toProp W.D with
      | true => rw [(hact.prop hp).2.2]; exact hl m
      | false => rw [(hact.noProp hp).2.2.1, hcv]; rfl
    · simp only [hmn, ↓reduceIte, List.append_nil]
      rw [← hl m]
      cases hp : c.toProp W.D with
      | true => rw [(hact.prop hp).2.2]; rfl
      | false => exact (hact.noProp hp).2.2.2.1 m hmn
  · intro m hm
    show getAttr (lower m) el'.attrs = _
    simp only
    rw [hcalls]
    by_cases hmn : m = n
    · subst hmn
      rw [hattr]
      simp only [↓reduceIte]
      rw [attrAfter_snoc, hcv, ha m hm]
    · simp only [hmn, ↓reduceIte, List.append_nil]
      rw [← ha m hm]
      cases hp : c.toProp W.D with
      | true => rw [(hact.prop hp).2.1]; rfl
      | false => exact (hact.noProp hp).2.2.2.2.1 _ fun e => hmn (hN m hm n hn e)

theorem dyn_inv {W : World V} {N : List String} {x : Nat} {t : TEl V U}
    (hN : ∀ a ∈ N, ∀ b ∈ N, lower a = lower b → a = b) (hi : "is" ∈ N) :
    ∀ (ops : List (DOp V)) {S : St V U}, DInv W N x t S → (∀ n v, .call n v ∈ ops → n ∈ N) →
      DInv W N x t (ops.foldl (dstep W x) S)
  | [], _, h, _ => h
  | o :: ops, S, h, ho => by
    refine dyn_inv hN hi ops ?_ fun n v hm => ho n v (List.mem_cons_of_mem _ hm)
    cases o with
    | call n v => exact (dyn_call hN hi h (ho n v (List.mem_cons_self ..)) v).1
    | define d =>
      simp only [dstep, step]
      split
      · exact h
      · obtain ⟨el, hx, h1, h2, h3⟩ := h.el
        obtain ⟨k1, k2, k3⟩ := upgrade_keeps W d el
        refine ⟨?_, el.upgrade W d, by simp [hx], k1.trans h1, ?_, ?_⟩
        · intro k hk
          have := h.seen k hk
          simp only [registered, List.any_append, Bool.or_eq_true] at this ⊢
          exact .inl this
        · intro n; rw [k3]; exact h2 n
        · intro n hn; rw [k2]; exact h3 n hn

/-- **The key is the value that `is` has** (ce.data.is-attribute), for an element of any local name whose `is`
    attribute has any value, at any place among its attributes: after any sequence of calls of
    SetCustomElementData for its attributes, `is` included, and of definitions of classes, a call for the
    attribute `n` asks the registry for the String that the last value of `is` set, or for the local name when
    `is` has no value (or was not applied yet) or the empty String. With that answer, the value is assigned to the property or gives
    the content attribute as the requirements ask (`Call.toProp`): the property for a setter when the key is
    registered, and for an object when it is not. The names of the attributes are distinct in the DOM. -/
theorem dyn_is {W : World V} {N : List String} {x : Nat} {t : TEl V U} {S₀ : St V U} (h : Fresh S₀ x t)
    (hN : ∀ a ∈ N, ∀ b ∈ N, lower a = lower b → a = b) (hi : "is" ∈ N) (ops : List (DOp V))
    (ho : ∀ n v, .call n v ∈ ops → n ∈ N) {n : String} (hn : n ∈ N) (v : V) :
    let S := ops.foldl (dstep W x) S₀
    let S' := dstep W x S (.call n v)
    let k := ceKey t.name (attrAfter W.D (calls x "is" S.trace))
    ∃ el el', S.els x = some el ∧ S'.els x = some el' ∧
      let c : Call V := ⟨v, registered S.reg k, el.setterNames.contains n⟩
      calls x n S'.trace = calls x n S.trace ++ [c] ∧
      assigned x n S'.trace = assigned x n S.trace ++ (if c.toProp W.D = true then [v] else []) ∧
      getAttr (lower n) el'.attrs =
        if c.toProp W.D = true then getAttr (lower n) el.attrs else attrOf W.D v := by
  have h0 : DInv W N x t S₀ := by
    obtain ⟨el, hx, h1, h2, h3⟩ := h.el
    refine ⟨h.seen, el, hx, h1, fun n => ?_, fun n _ => ?_⟩
    · rw [h2, h.calls]; rfl
    · rw [h3, h.calls]; rfl
  obtain ⟨_, _, el, el', h1, h2, h3, h4, h5⟩ := dyn_call hN hi (dyn_inv hN hi ops h0 ho) hn v
  refine ⟨el, el', h1, h2, ?_, ?_, h5⟩
  · simpa [dstep] using h3 n
  · simpa [dstep] using h4 n

end

end SvelteElements.Pkg19CustomElements07
