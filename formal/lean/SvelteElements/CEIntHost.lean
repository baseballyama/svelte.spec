/-
  Annex D.12 (SvelteElements), area "ce-int": one custom element host across any number of
  destructions and re-creations of its instance (sec-custom-elements, sec-annex-d-elements-ce-int).

  The composed host of `ExtCompose.lean` (`XHost`, `xstep`, `xrunT`) already performs the steps of
  connectedCallback and disconnectedCallback; the theorems of `ExtComposeProofs.lean` about slots
  and listeners are stated for one creation, or for runs that destroy no instance. Here the runs
  are observed at every creation (`xcre`, `xtrace`), and the theorems hold for runs with any number
  of connections, disconnections and microtasks:

  * `x_slots_recreate`: `$$slots` of every instance, as ce.slot.slots-object requires it after its
    correction (the slot names with a child at the creation, and `default` when the instance
    receives a truthy `children` prop, ce.slot.children), is determined by the child nodes and the
    attributes at that creation and at the earlier ones: `default` is present iff the default slot
    has content now, or some earlier creation saw content for it (step 7.a stored the slot
    snippet), or the first attribute for `children` found by a creation is a non-empty String
    (step 8 stored it, ce.lifecycle.unknown-attributes). The run `xcre` keeps the entry `children`
    of [[Data]] next to the composed host (`dataChildren`), because the composed host stores only
    the value of step 7.a (`XHost.children`) and not the attribute of step 8;
  * `x_regs_recreate`: the component event registrations of every instance, when it is created
    (sec-host-connected steps 16 and 17), are exactly the listeners added since the previous
    creation (or since the element was created) and not removed since: a listener added before a
    creation is not registered on the instance after the next one (`x_listener_lost`).

  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ce-int).
-/
import SvelteElements.ExtComposeProofs

namespace SvelteElements.CE.CEInt

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V : Type}

/-! ## Runs observed at every step -/

/-- Induction over the steps of a run of the composed host (sec-annex-d-elements-ext): a property
    kept by every step holds after the run. -/
theorem xrunT_ind (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (P : XHost V → Prop)
    (hP : ∀ xs h' op, P xs → hstep C O xs.h op = .ok h' → P (xpost C tpl css xs h' op)) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (r : XHost V × List EvOp), P xs →
      xrunT C O tpl css xs ops = .ok r → P r.1
  | [], xs, r, hx, h => by
    simp only [xrunT, pure, Except.pure] at h
    cases h; exact hx
  | op :: ops, xs, r, hx, h => by
    obtain ⟨xs', r', h1, h2, rfl⟩ := xrunT_cons h
    obtain ⟨h', hh, rfl⟩ := xstep_ok h1
    exact xrunT_ind C O tpl css P hP ops _ r' (hP xs h' op hx hh) h2

/-- Whether the step from `xs` to the props part `h'` creates the instance (the creation
    microtask of sec-host-connected, steps 14 to 17). -/
def creates (xs : XHost V) (h' : Host V) : Bool := xs.h.inst.isNone && h'.inst.isSome

/-- Whether the step destroys the instance (the microtask of sec-host-disconnected, step 2.a). -/
def destroys (xs : XHost V) (h' : Host V) : Bool := xs.h.inst.isSome && h'.inst.isNone
/-! ## The entry `children` of [[Data]] at each creation -/

/-- ToBoolean of the value stored under `children` in [[Data]], false without an entry
    (sec-host-connected step 7.a; the slot snippet is a function). -/
def tr (c : Option ChildrenVal) : Bool := (c.map ChildrenVal.truthy).getD false

/-- The value of the first attribute of the element, in attribute order, whose prop name is
    `children` (step 8 of sec-host-connected with PropNameForAttribute, sec-propnameforattribute,
    and ce.lifecycle.unknown-attributes: it is stored unconverted). -/
def childAttr (defs : List PropDef) (attrs : List (String × String)) : Option String :=
  (attrs.find? fun p => propNameForAttr defs p.1 == "children").map (·.2)

/-- The entry `children` of [[Data]] after steps 7 and 8 of sec-host-connected, from the entry
    before (`S`), the child nodes when the microtask runs and the attribute value `ca` of
    `childAttr`: step 7.a stores the slot snippet when the default slot has content and the entry
    is missing or falsy; step 8 then stores the attribute value when there is still no entry.
    ToBoolean of a String is false only for the empty String
    ([ECMA-262 ToBoolean](https://tc39.es/ecma262/#sec-toboolean)). -/
def dataChildren (tpl : List SlotEl) (kids : List HChild) (ca : Option String)
    (S : Option ChildrenVal) : Option ChildrenVal :=
  match (slotsRecord (slotNames tpl) (existing kids) S).2 with
  | some c => some c
  | none => ca.map fun s => .user (s != "")

/-- `$$slots` of a hosted legacy instance as ce.slot.slots-object requires it, as corrected: the
    names of the slots record of the instance (sec-host-connected step 7, the record that the
    composed host keeps, `xs.slots`) and `default` when the instance receives a truthy `children`
    prop (ce.slot.children: the entry `children` of [[Data]], `S`, passed by step 11). The
    reference implementation computes it this way (`sanitize_slots`). -/
def dollarSlotsS (xs : XHost V) (S : Option ChildrenVal) : List String :=
  (xs.slots.getD []).map (·.1) ++ (if tr S then ["default"] else [])

/-- What a creation is observed with: the child nodes of the element when the creation microtask
    runs (sec-host-connected step 5), the value of the attribute that step 8 reads for `children`,
    and `$$slots` of the new instance. -/
structure CObs where
  kids : List HChild
  ca : Option String
  slots : List String

/-- One operation of a run of the composed host that also keeps the entry `children` of [[Data]]
    (`dataChildren`, at each creation, from the attributes `xs.h.attrs` of the host machine and the
    child nodes `xs.kids` when the creation microtask runs) and returns the observation of a
    creation (sec-annex-d-elements-ce-int). -/
def cstep (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (xs : XHost V)
    (S : Option ChildrenVal) (op : XOp V) : Except V (XHost V × Option ChildrenVal × Option CObs) := do
  let h' ← hstep C O xs.h op
  let xs' := xpost C tpl css xs h' op
  if creates xs h' then
    let ca := childAttr C.defs xs.h.attrs
    let S' := dataChildren tpl xs.kids ca S
    pure (xs', S', some ⟨xs.kids, ca, dollarSlotsS xs' S'⟩)
  else pure (xs', S, none)

/-- A run of `cstep`, recording the observation of every creation, appended to `acc`. -/
def xcre (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    XHost V → Option ChildrenVal → List CObs → List (XOp V) →
      Except V (XHost V × Option ChildrenVal × List CObs)
  | xs, S, acc, [] => pure (xs, S, acc)
  | xs, S, acc, op :: ops => do
    let (xs', S', o) ← cstep C O tpl css xs S op
    xcre C O tpl css xs' S' (acc ++ o.toList) ops

/-- The loop of step 7 of connectedCallback (sec-host-connected) as a step function. -/
def recStep (ex : List String) (acc : List (String × SlotVal) × Option ChildrenVal) (n : String) :
    List (String × SlotVal) × Option ChildrenVal :=
  if ex.contains n then
    if n = "default" && !(acc.2.map ChildrenVal.truthy).getD false then
      (acc.1 ++ [("default", .yes)], some .slotSnippet)
    else (acc.1 ++ [(n, .snippet n)], acc.2)
  else acc

theorem slotsRecord_eq (names ex : List String) (ch : Option ChildrenVal) :
    slotsRecord names ex ch = names.foldl (recStep ex) ([], ch) := rfl

/-- Step 7.a of sec-host-connected for any stored value: the loop stores the slot snippet exactly
    when `default` is a slot name with content and the stored value is missing or falsy, and
    otherwise keeps the stored value. -/
theorem recFold_gen (ex : List String) :
    ∀ (names : List String) (acc : List (String × SlotVal) × Option ChildrenVal),
      (names.foldl (recStep ex) acc).2 =
        if "default" ∈ names ∧ "default" ∈ ex ∧ tr acc.2 = false then some .slotSnippet else acc.2
  | [], acc => by simp
  | n :: ns, acc => by
    simp only [List.foldl_cons]
    rw [recFold_gen ex ns]
    unfold recStep
    by_cases hx : ex.contains n = true
    · have hx' : n ∈ ex := by simpa using hx
      simp only [hx, ↓reduceIte]
      by_cases hd : (n = "default" && !(acc.2.map ChildrenVal.truthy).getD false) = true
      · simp only [hd, ↓reduceIte]
        have hn : n = "default" := by simpa using ((Bool.and_eq_true _ _).mp hd).1
        have ht : tr acc.2 = false := by
          have := ((Bool.and_eq_true _ _).mp hd).2; simpa [tr] using this
        subst hn
        simp only [tr] at ht
        simp [tr, hx', ht]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have hd' : n = "default" → tr acc.2 = true := by
          intro hn; subst hn
          cases e : tr acc.2
          · exfalso; apply hd; simp [tr] at e; simp [e]
          · rfl
        by_cases hn : n = "default"
        · have := hd' hn; subst hn; simp [this]
        · simp [List.mem_cons, Ne.symm hn]
    · have hx' : n ∉ ex := by simpa using hx
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      by_cases hn : n = "default"
      · subst hn; simp [hx']
      · simp [List.mem_cons, Ne.symm hn]

theorem mem_keys_iff {β : Type} (l : List (String × β)) (k : String) :
    k ∈ l.map (·.1) ↔ (l.lookup k).isSome = true := by
  rw [List.lookup_isSome_iff]
  simp only [List.mem_map, beq_iff_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

theorem mem_existing (cs : List HChild) (k : String) :
    k ∈ existing cs ↔ ∃ c ∈ cs, c.slotName = k := by
  simp [existing]

theorem mem_slotNames (tpl : List SlotEl) (k : String) :
    k ∈ slotNames tpl ↔ k ∈ tpl.map SlotEl.name := by
  simp [slotNames, List.mem_eraseDups]

/-- Whether the default slot has content at a creation: the template has a default slot and the
    element has a child for it. -/
def KHas (tpl : List SlotEl) (kids : List HChild) : Prop :=
  "default" ∈ tpl.map SlotEl.name ∧ ∃ c ∈ kids, c.slotName = "default"

instance (tpl : List SlotEl) (kids : List HChild) : Decidable (KHas tpl kids) := by
  unfold KHas; infer_instance

theorem dataChildren_eq (tpl : List SlotEl) (kids : List HChild) (ca : Option String)
    (S : Option ChildrenVal) :
    dataChildren tpl kids ca S =
      if KHas tpl kids ∧ tr S = false then some .slotSnippet
      else match S with
        | some c => some c
        | none => ca.map fun s => .user (s != "") := by
  unfold dataChildren
  rw [slotsRecord_eq, recFold_gen]
  simp only [mem_slotNames, mem_existing]
  by_cases h : KHas tpl kids ∧ tr S = false
  · have h' : ("default" ∈ tpl.map SlotEl.name ∧ (∃ c ∈ kids, c.slotName = "default") ∧
        tr S = false) := ⟨h.1.1, h.1.2, h.2⟩
    simp only [h', and_self, ↓reduceIte, h]
  · have h' : ¬ ("default" ∈ tpl.map SlotEl.name ∧ (∃ c ∈ kids, c.slotName = "default") ∧
        tr S = false) := fun x => h ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    simp only [h', ↓reduceIte, h]

/-- The keys of the slots record of the instance created by a step of the composed host: the slot
    names of the template with content (sec-host-connected step 7, ce.slot.slots-object). -/
theorem xpost_keys (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) (hc : creates xs h' = true) (k : String) :
    k ∈ ((xpost C tpl css xs h' op).slots.getD []).map (·.1) ↔
      k ∈ tpl.map SlotEl.name ∧ ∃ c ∈ xs.kids, c.slotName = k := by
  have hn : xs.h.inst = none := by
    unfold creates at hc; cases e : xs.h.inst <;> simp_all
  have hs' : h'.inst.isSome = true := ((Bool.and_eq_true _ _).mp hc).2
  rw [(x_slots_create C tpl css xs h' op hn hs').1, Option.getD_some, mem_keys_iff, slots_object]

/-! ## `$$slots` across re-creations -/

theorem split_snoc {α : Type} (pre suf acc : List α) (e' e : α)
    (h : pre ++ e' :: suf = acc ++ [e]) :
    (suf = [] ∧ pre = acc ∧ e' = e) ∨ (∃ suf', suf = suf' ++ [e] ∧ acc = pre ++ e' :: suf') := by
  rcases List.eq_nil_or_concat suf with rfl | ⟨L, b, rfl⟩
  · have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact Or.inl ⟨rfl, this.1, this.2⟩
  · rw [List.concat_eq_append, show pre ++ e' :: (L ++ [b]) = (pre ++ e' :: L) ++ [b] by simp] at h
    have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact Or.inr ⟨L, by rw [this.2]; simp, this.1.symm⟩

/-- Whether an earlier creation saw content for the default slot of the template. -/
def KDef (tpl : List SlotEl) (pre : List CObs) : Prop := ∃ e ∈ pre, KHas tpl e.kids

/-- The value of the first creation, in order, at which the element had an attribute for
    `children`. -/
def firstCA : List CObs → Option String
  | [] => none
  | e :: es => match e.ca with
    | some s => some s
    | none => firstCA es

theorem firstCA_snoc (acc : List CObs) (e : CObs) :
    firstCA (acc ++ [e]) = match firstCA acc with
      | some s => some s
      | none => e.ca := by
  induction acc with
  | nil => simp only [List.nil_append, firstCA]; cases e.ca <;> rfl
  | cons a acc ih =>
    simp only [List.cons_append, firstCA]
    cases a.ca with
    | some s => rfl
    | none => exact ih

/-- What ce.slot.slots-object (as corrected), ce.slot.children and steps 7 and 8 of
    sec-host-connected require of the observations of `xcre`: every observation `e`, preceded by
    the observations `pre`, has in `$$slots` exactly the slot names of the template with content
    at that creation, and `default` when an earlier creation saw content for the default slot
    (the slot snippet stored by step 7.a is passed again) or when the first attribute for
    `children`, at this creation or an earlier one, is a non-empty String (step 8 stored it). -/
def SlotsOK (tpl : List SlotEl) (L : List CObs) : Prop :=
  ∀ pre e suf, L = pre ++ e :: suf → ∀ k, k ∈ e.slots ↔
    (k ∈ tpl.map SlotEl.name ∧ ∃ c ∈ e.kids, c.slotName = k) ∨
    (k = "default" ∧ (KDef tpl pre ∨ ∃ s, firstCA (pre ++ [e]) = some s ∧ s ≠ ""))

theorem slotsOK_snoc (tpl : List SlotEl) (acc : List CObs) (e : CObs) (hacc : SlotsOK tpl acc)
    (he : ∀ k, k ∈ e.slots ↔ (k ∈ tpl.map SlotEl.name ∧ ∃ c ∈ e.kids, c.slotName = k) ∨
      (k = "default" ∧ (KDef tpl acc ∨ ∃ s, firstCA (acc ++ [e]) = some s ∧ s ≠ ""))) :
    SlotsOK tpl (acc ++ [e]) := by
  intro pre e' suf hL
  rcases split_snoc pre suf acc e' e hL.symm with ⟨_, rfl, rfl⟩ | ⟨suf', _, hacc'⟩
  · exact he
  · exact hacc pre e' suf' hacc'

/-- The invariant of `xcre`: the entry `children` of [[Data]] is truthy exactly when an earlier
    creation saw content for the default slot or the first attribute value for `children` is not
    empty, and it is missing exactly when neither happened. -/
def CInv (tpl : List SlotEl) (S : Option ChildrenVal) (acc : List CObs) : Prop :=
  (tr S = true ↔ KDef tpl acc ∨ ∃ s, firstCA acc = some s ∧ s ≠ "") ∧
    (S = none ↔ ¬ KDef tpl acc ∧ firstCA acc = none)

theorem KDef_snoc (tpl : List SlotEl) (acc : List CObs) (e : CObs) :
    KDef tpl (acc ++ [e]) ↔ KDef tpl acc ∨ KHas tpl e.kids := by
  simp [KDef]

theorem cinv_step (tpl : List SlotEl) (S : Option ChildrenVal) (acc : List CObs) (e : CObs)
    (hi : CInv tpl S acc) :
    CInv tpl (dataChildren tpl e.kids e.ca S) (acc ++ [e]) := by
  obtain ⟨i1, i2⟩ := hi
  rw [dataChildren_eq]
  unfold CInv
  rw [firstCA_snoc, KDef_snoc]
  by_cases hk : KHas tpl e.kids ∧ tr S = false
  · rw [ite_eq_left hk]
    refine ⟨?_, ?_⟩
    · simp only [tr, Option.map_some, ChildrenVal.truthy, Option.getD_some, true_iff]
      exact Or.inl (Or.inr hk.1)
    · simp only [reduceCtorEq, false_iff, not_and]
      exact fun h => absurd (Or.inr hk.1) h
  · rw [ite_eq_right hk]
    cases S with
    | some c =>
      have hne : KDef tpl acc ∨ ∃ s, firstCA acc = some s := by
        by_cases hkd : KDef tpl acc
        · exact Or.inl hkd
        · cases hf : firstCA acc with
          | some s => exact Or.inr ⟨s, rfl⟩
          | none => exact absurd (i2.mpr ⟨hkd, hf⟩) (by simp)
      have hK : KHas tpl e.kids → tr (some c) = true := by
        intro h
        cases e2 : tr (some c)
        · exact absurd ⟨h, e2⟩ hk
        · rfl
      dsimp only
      refine ⟨?_, ?_⟩
      · constructor
        · intro ht
          rcases i1.mp ht with h | ⟨s, hs, hs'⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨s, by rw [hs], hs'⟩
        · rintro ((h | h) | ⟨s, hs, hs'⟩)
          · exact i1.mpr (Or.inl h)
          · exact hK h
          · cases hf : firstCA acc with
            | some s0 =>
              rw [hf] at hs
              simp only [Option.some.injEq] at hs
              exact i1.mpr (Or.inr ⟨s0, hf, by rw [hs]; exact hs'⟩)
            | none =>
              rcases hne with h | ⟨s1, h1⟩
              · exact i1.mpr (Or.inl h)
              · rw [hf] at h1; cases h1
      · simp only [reduceCtorEq, false_iff, not_and]
        intro hn
        rcases hne with h | ⟨s, hs⟩
        · exact absurd (Or.inl h) hn
        · rw [hs]; simp
    | none =>
      obtain ⟨hnk, hnf⟩ := i2.mp rfl
      have hnk' : ¬ KHas tpl e.kids := fun h => hk ⟨h, rfl⟩
      rw [hnf]
      dsimp only
      cases e.ca with
      | none => simp [tr, hnk, hnk']
      | some s => simp [tr, ChildrenVal.truthy, hnk, hnk']

theorem xcre_inv (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (S : Option ChildrenVal) (acc : List CObs)
      (r : XHost V × Option ChildrenVal × List CObs),
      CInv tpl S acc → SlotsOK tpl acc → xcre C O tpl css xs S acc ops = .ok r → SlotsOK tpl r.2.2
  | [], xs, S, acc, r, _, hok, h => by
    simp only [xcre, pure, Except.pure] at h; cases h; exact hok
  | op :: ops, xs, S, acc, r, hinv, hok, h => by
    simp only [xcre] at h
    obtain ⟨⟨xs', S', o⟩, h1, h2⟩ := except_bind_ok h
    unfold cstep at h1
    obtain ⟨h', hh, h3⟩ := except_bind_ok h1
    simp only at h3
    by_cases hc : creates xs h' = true
    · simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      simp only [Option.toList_some] at h2
      have hstep := cinv_step tpl S acc ⟨xs.kids, childAttr C.defs xs.h.attrs,
        dollarSlotsS (xpost C tpl css xs h' op)
          (dataChildren tpl xs.kids (childAttr C.defs xs.h.attrs) S)⟩ hinv
      apply xcre_inv C O tpl css ops _ _ _ r hstep _ h2
      apply slotsOK_snoc tpl acc _ hok
      intro k
      simp only [dollarSlotsS, List.mem_append, xpost_keys C tpl css xs h' op hc k]
      have ht := hstep.1
      simp only at ht
      rw [KDef_snoc] at ht
      by_cases hkd : k = "default"
      · subst hkd
        simp only [List.mem_ite_nil_right, List.mem_singleton, and_true, true_and]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · rcases ht.mp h with (h | h) | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (ht.mpr (Or.inl (Or.inl h)))
          · exact Or.inr (ht.mpr (Or.inr h))
      · simp [hkd]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      simp only [Option.toList_none, List.append_nil] at h2
      exact xcre_inv C O tpl css ops _ _ _ r hinv hok h2

/-- ce.slot.slots-object (as corrected), ce.slot.children and ce.lifecycle.unknown-attributes
    across re-creations: for every run of the composed host from a new element, with any child
    node changes, attribute writes (an attribute `children` included), connections,
    disconnections, microtasks and flushes, the instance created at each creation has in
    `$$slots` exactly

    * the slot names `k` of the template for which the element has a child at that creation, and
    * `default`, when an earlier creation saw content for the default slot of the template (the
      slot snippet that step 7.a stored under `children` is passed to every later instance, even
      if the element no longer has a child for the default slot), or when the first attribute
      for `children` that a creation, this one or an earlier one, found (step 8 stores it
      unconverted, and no later step replaces it) is a non-empty String.

    The component's props definition has no prop named `children` (`hc`): with one, property
    writes and attribute changes also write the entry, which this run does not follow. The
    second case of the first item is the inconsistency of sec-annex-d-elements-ext-findings:
    `x_dollar_slots` (the requirement as it was) describes the first creation only. -/
theorem x_slots_recreate (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (_hc : ∀ d ∈ C.defs, d.name ≠ "children")
    (cfg : ShadowCfg) (s : Bool) (ops : List (XOp V))
    (r : XHost V × Option ChildrenVal × List CObs)
    (hr : xcre C O tpl css (XHost.new cfg s) none [] ops = .ok r)
    (pre : List CObs) (e : CObs) (suf : List CObs) (he : r.2.2 = pre ++ e :: suf) (k : String) :
    k ∈ e.slots ↔
      (k ∈ tpl.map SlotEl.name ∧ ∃ c ∈ e.kids, c.slotName = k) ∨
      (k = "default" ∧ (KDef tpl pre ∨ ∃ s, firstCA (pre ++ [e]) = some s ∧ s ≠ "")) :=
  xcre_inv C O tpl css ops _ none [] r ⟨by simp [tr, KDef, firstCA], by simp [KDef, firstCA]⟩
    (fun pre e suf h => by cases pre <;> simp at h) hr pre e suf he k

/-! ## Component event registrations across re-creations -/

/-- The observable events of a run for the component event registrations
    (sec-host-event-listeners): an addition and a removal of a listener (type, listener), the
    creation of an instance with the registrations it has then (sec-host-connected step 16), and
    the destruction of the instance (sec-host-disconnected step 2.a). -/
inductive TEv where
  | add (p : String × Nat)
  | rem (p : String × Nat)
  | cre (regs : List (String × Nat))
  | des
deriving DecidableEq, Repr

/-- The events of one step of the composed host. -/
def tevs (xs : XHost V) (h' : Host V) (x' : XHost V) : XOp V → List TEv
  | .add t l _ => [.add (t, l)]
  | .remove t l _ => [.rem (t, l)]
  | _ => if creates xs h' then [.cre x'.ev.regs]
    else if destroys xs h' then [.des] else []

/-- A run of the composed host that records the events `TEv` (sec-annex-d-elements-ce-int). -/
def xtrace (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    XHost V → List TEv → List (XOp V) → Except V (XHost V × List TEv)
  | xs, acc, [] => pure (xs, acc)
  | xs, acc, op :: ops => do
    let h' ← hstep C O xs.h op
    let xs' := xpost C tpl css xs h' op
    xtrace C O tpl css xs' (acc ++ tevs xs h' xs' op) ops

/-- The listeners added since the last creation of the events and not removed since, in order
    (sec-host-addeventlistener step 1, sec-host-removeeventlistener step 2 as
    ce.event.remove-before-creation requires it, sec-host-connected step 17): the value of
    [[PendingListeners]], computed from the events alone. -/
def pendStep (l : List (String × Nat)) : TEv → List (String × Nat)
  | .add p => l ++ [p]
  | .rem p => l.erase p
  | .cre _ => []
  | .des => l

def pendOf (tr : List TEv) : List (String × Nat) := tr.foldl pendStep []

/-- The invariant of `xtrace`: [[PendingListeners]] is `pendOf` of the events so far, and there is
    no registration without an instance. -/
def TInv (xs : XHost V) (tr : List TEv) : Prop :=
  XInv xs ∧ xs.ev.pending = pendOf tr ∧ (xs.ev.inst = false → xs.ev.regs = [])

/-- What sec-host-connected steps 16 and 17 give for the events of a run: every creation registers
    exactly the listeners added since the previous creation (or since the element was created)
    and not removed since. -/
def TraceOK (tr : List TEv) : Prop :=
  ∀ pre R suf, tr = pre ++ .cre R :: suf → R = pendOf pre

theorem traceOK_append (acc : List TEv) (e : TEv) (hacc : TraceOK acc)
    (he : ∀ R, e = .cre R → R = pendOf acc) : TraceOK (acc ++ [e]) := by
  intro pre R suf hL
  rcases split_snoc pre suf acc (.cre R) e hL.symm with ⟨_, rfl, rfl⟩ | ⟨suf', _, hacc'⟩
  · exact he R rfl
  · exact hacc pre R suf' hacc'

theorem pendOf_append (a b : List TEv) : pendOf (a ++ b) = b.foldl pendStep (pendOf a) := by
  simp [pendOf, List.foldl_append]

theorem xtrace_inv (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (ops : List (XOp V)) (xs : XHost V) (acc : List TEv) (r : XHost V × List TEv),
      TInv xs acc → TraceOK acc → xtrace C O tpl css xs acc ops = .ok r → TraceOK r.2
  | [], xs, acc, r, _, hok, h => by
    simp only [xtrace, pure, Except.pure] at h; cases h; exact hok
  | op :: ops, xs, acc, r, hinv, hok, h => by
    simp only [xtrace, bind, Except.bind] at h
    cases hh : hstep C O xs.h op with
    | error e => rw [hh] at h; cases h
    | ok h' =>
      rw [hh] at h
      simp only at h
      obtain ⟨hx, hp, hr⟩ := hinv
      have hx' := xpost_inv C tpl css xs h' op hx
      apply xtrace_inv C O tpl css ops _ _ r _ _ h
      · -- the invariant after the step
        refine ⟨hx', ?_, ?_⟩
        · cases op with
          | add t l c =>
            have : h' = xs.h := by
              simp only [hstep, pure, Except.pure, Except.ok.injEq] at hh; exact hh.symm
            subst this
            have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
            have hd : (xs.h.inst.isSome && xs.h.inst.isNone) = false := by cases xs.h.inst <;> rfl
            simp [xpost, xlife, xmid, hc, hd, tevs, addL, pendOf_append, pendStep, hp]
          | remove t l c =>
            have : h' = xs.h := by
              simp only [hstep, pure, Except.pure, Except.ok.injEq] at hh; exact hh.symm
            subst this
            have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
            have hd : (xs.h.inst.isSome && xs.h.inst.isNone) = false := by cases xs.h.inst <;> rfl
            simp [xpost, xlife, xmid, hc, hd, tevs, removeReq, removeSpec, pendOf_append, pendStep, hp]
          | _ =>
            simp only [tevs, pendOf_append]
            unfold creates destroys
            simp only [xpost, xfirst_ev]
            unfold xlife
            split
            · rename_i hc
              have hn : xs.ev.inst = false := by
                rw [hx.1]; cases e : xs.h.inst <;> simp_all
              simp [createE, hn, xmid, pendStep]
            · split
              · simp [xmid, pendStep, hp]
              · simp [xmid, hp]
        · intro hn
          have : (xpost C tpl css xs h' op).ev.inst = false := hn
          cases op with
          | add t l c =>
            have : h' = xs.h := by
              simp only [hstep, pure, Except.pure, Except.ok.injEq] at hh; exact hh.symm
            subst this
            have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
            have hd : (xs.h.inst.isSome && xs.h.inst.isNone) = false := by cases xs.h.inst <;> rfl
            simp [xpost, xlife, xmid, hc, hd, addL] at hn ⊢
            simp [hn, hr hn]
          | remove t l c =>
            have : h' = xs.h := by
              simp only [hstep, pure, Except.pure, Except.ok.injEq] at hh; exact hh.symm
            subst this
            have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
            have hd : (xs.h.inst.isSome && xs.h.inst.isNone) = false := by cases xs.h.inst <;> rfl
            simp [xpost, xlife, xmid, hc, hd, removeReq, removeSpec] at hn ⊢
            simp [hn, hr hn]
          | _ =>
            simp only [xpost, xfirst_ev] at hn ⊢
            unfold xlife at hn ⊢
            split
            · rename_i hc
              simp only [hc, ↓reduceIte] at hn
              have hn0 : xs.ev.inst = false := by
                rw [hx.1]; cases e : xs.h.inst <;> simp_all
              simp [createE, hn0, xmid] at hn
            · rename_i hc
              simp only [hc, Bool.false_eq_true, ↓reduceIte] at hn
              split
              · rfl
              · rename_i hd
                simp only [hd, Bool.false_eq_true, ↓reduceIte, xmid] at hn ⊢
                exact hr hn
      · -- the events of the step keep TraceOK
        have hcre : ∀ R, TEv.cre R ∈ tevs xs h' (xpost C tpl css xs h' op) op → R = pendOf acc := by
          intro R hm
          cases op with
          | add t l c => simp [tevs] at hm
          | remove t l c => simp [tevs] at hm
          | _ =>
            simp only [tevs] at hm
            split at hm
            · rename_i hc
              simp only [List.mem_singleton, TEv.cre.injEq] at hm
              subst hm
              have hn0 : xs.ev.inst = false := by
                unfold creates at hc
                rw [hx.1]; cases e : xs.h.inst <;> simp_all
              unfold creates at hc
              simp [xpost, xlife, hc, createE, hn0, xmid, hr hn0, hp]
            · split at hm <;> simp at hm
        have hlen : (tevs xs h' (xpost C tpl css xs h' op) op).length ≤ 1 := by
          cases op <;> simp only [tevs] <;> (try split) <;> (try split) <;> simp
        generalize tevs xs h' (xpost C tpl css xs h' op) op = l at hcre hlen
        match l, hlen with
        | [], _ => simpa using hok
        | [e], _ => exact traceOK_append acc e hok (fun R hR => hcre R (by simp [hR]))

/-- sec-host-connected steps 16 and 17 with sec-host-addeventlistener step 1 and
    sec-host-removeeventlistener step 2 (as ce.event.remove-before-creation requires it), across
    any number of re-creations: for every run of the composed host from a new element, each
    instance is created with exactly the component event registrations of the listeners added
    since the previous creation (or since the element was created) and not removed since
    (`pendOf` of the events before it). The algorithm therefore determines which listeners a
    re-created instance has, which Annex E calls implementation-defined
    (sec-annex-e-custom-elements-list). -/
theorem x_regs_recreate (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (cfg : ShadowCfg) (s : Bool) (ops : List (XOp V)) (r : XHost V × List TEv)
    (hr : xtrace C O tpl css (XHost.new cfg s) [] ops = .ok r)
    (pre : List TEv) (R : List (String × Nat)) (suf : List TEv)
    (he : r.2 = pre ++ .cre R :: suf) : R = pendOf pre :=
  xtrace_inv C O tpl css ops _ [] r ⟨xinv_new cfg s, rfl, fun _ => rfl⟩
    (fun pre R suf h => by cases pre <;> simp at h) hr pre R suf he

theorem pendStep_fold_sub : ∀ (tr : List TEv) (l : List (String × Nat)) (p : String × Nat),
    p ∈ tr.foldl pendStep l → p ∈ l ∨ TEv.add p ∈ tr
  | [], _, _, h => Or.inl h
  | e :: tr, l, p, h => by
    simp only [List.foldl_cons] at h
    rcases pendStep_fold_sub tr _ p h with h1 | h1
    · cases e with
      | add q =>
        simp only [pendStep, List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | rfl
        · exact Or.inl h1
        · exact Or.inr (by simp)
      | rem q => exact Or.inl (List.mem_of_mem_erase h1)
      | cre _ => simp [pendStep] at h1
      | des => exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- A consequence of `x_regs_recreate`: a listener that was not added again after a creation is
    not registered on the instance created next after it. A listener added before the first
    connection, for example, receives the component events of the first instance only, although
    it stays a DOM listener of the element (ce.event.dom-listener). -/
theorem x_listener_lost (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (cfg : ShadowCfg) (s : Bool) (ops : List (XOp V)) (r : XHost V × List TEv)
    (hr : xtrace C O tpl css (XHost.new cfg s) [] ops = .ok r)
    (a mid : List TEv) (R1 R2 : List (String × Nat)) (suf : List TEv)
    (he : r.2 = a ++ .cre R1 :: mid ++ .cre R2 :: suf) (p : String × Nat)
    (hp : TEv.add p ∉ mid) : p ∉ R2 := by
  intro hm
  have := x_regs_recreate C O tpl css cfg s ops r hr (a ++ .cre R1 :: mid) R2 suf (by rw [he])
  rw [this, pendOf_append] at hm
  simp only [List.foldl_cons, pendStep] at hm
  rcases pendStep_fold_sub mid [] p hm with h1 | h1
  · simp at h1
  · exact hp h1

end SvelteElements.CE.CEInt
