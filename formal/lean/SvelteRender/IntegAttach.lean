/-
  Annex D.6 (SvelteRender), render integration: attachment keys, attachments in spread attributes
  and attachments on components.

  ApplySpreadAttachments (sec-applyspreadattachments) runs every time the merged object of the
  spread attributes of an element is recomputed (sec-attach-spread): the effects of the attachment
  keys whose value became falsy are destroyed (step 1), and for each own Symbol-keyed property in
  order, a value that is not strictly equal to the previous one destroys the old effect and applies
  the new value with ApplyAttachment (step 2). An attach tag on a component adds to the props of
  the instance a property under a new attachment key (attach.component.prop); a component that
  spreads its (rest) props onto an element passes these properties to ApplySpreadAttachments
  (attach.component.spread). JavaScript values are a parameter `V`; ToBoolean, IsStrictlyEqual and
  whether a call of an attachment returns a function are an oracle (`AttOracle`).
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-integration).
-/
namespace SvelteRender.Integ

/-- A property key of a spread object: an attachment key (a Symbol created by
    `createAttachmentKey`, sec-attachment-keys), another Symbol, or a String. -/
inductive PKey where
  | att (n : Nat)
  | sym (n : Nat)
  | str (s : String)
deriving DecidableEq, Repr

/-- What the definitions need of ECMAScript, an external standard given as an oracle: ToBoolean
    (sec-applyspreadattachments step 1, sec-applyattachment step 3.e), IsStrictlyEqual
    (sec-applyspreadattachments step 2.b), and whether calling the attachment returns a function
    (its cleanup, sec-applyattachment). -/
structure AttOracle (V : Type) where
  truthy : V → Bool
  strictEq : V → V → Bool
  returnsFn : V → Bool

/-- An attachment is called with the element, or its cleanup runs (sec-applyattachment). -/
inductive AttEv (V : Type) where
  | call (k : Nat) (v : V)
  | cleanup (k : Nat) (v : V)

variable {V : Type} (A : AttOracle V)

/-- The value of key `k` in an object, if it has the property. (sec-applyspreadattachments) -/
def getP (o : List (PKey × V)) (k : PKey) : Option V := (o.find? (·.1 = k)).map (·.2)

/-- DestroyEffect of the effect of an attachment applied with the value `v`: its cleanup runs when
    the value was called (it is truthy, sec-applyattachment step 3.e) and the call returned a
    function (sec-applyattachment, sec-destroyeffect). -/
def destroyAtt (k : Nat) (v : V) : List (AttEv V) :=
  if A.truthy v && A.returnsFn v then [.cleanup k v] else []

/-- ApplyAttachment with a value that does not change (sec-applyattachment step 3.e): the value is
    called with the element when it is truthy. -/
def applyAtt (k : Nat) (v : V) : List (AttEv V) := if A.truthy v then [.call k v] else []

/-- The mapping `effects` of ApplySpreadAttachments (sec-attach-spread): for each attachment key, in
    the order in which it was first given an entry, the value its effect applied, or `none` once
    that effect has been destroyed. Step 1 does not remove an entry, and setting the entry of a key
    that has one keeps its place, as for the properties of an ECMAScript object. -/
abbrev Effs (V : Type) := List (Nat × Option V)

/-- The value of the live effect of key `k`, if any. (sec-applyspreadattachments) -/
def lookupEff (effs : Effs V) (k : Nat) : Option V := (effs.find? (·.1 = k)).bind (·.2)

/-- Set the entry of key `k` (sec-applyspreadattachments step 2.b.ii). -/
def setEff (effs : Effs V) (k : Nat) (v : Option V) : Effs V :=
  if effs.any (·.1 == k) then effs.map (fun p => if p.1 = k then (k, v) else p) else effs ++ [(k, v)]

/-- The state of one ApplySpreadAttachments: the cleanups that ran (DestroyEffect runs a teardown at
    once, sec-destroyeffect), the calls of the attachments whose `user` effects were created (they
    run at the flush, in the order of creation, sec-applyattachment step 3, sec-runusereffects), and
    the mapping `effects`. -/
abbrev SA (V : Type) := List (AttEv V) × List (AttEv V) × Effs V

/-- Step 2 of ApplySpreadAttachments for one own property of `next`
    (sec-applyspreadattachments): for an attachment key whose value is not strictly equal to its
    value in `previous` (or when `previous` is undefined), the old effect is destroyed and a new one
    created, which applies the value at the flush. -/
def stepSpread (prev : Option (List (PKey × V))) (acc : SA V) (p : PKey × V) : SA V :=
  match p with
  | (.att k, n) =>
    let changed := match prev with
      | none => true
      | some pr => match getP pr (.att k) with
        | some o => !A.strictEq n o
        | none => true
    if changed then
      let ev := ((lookupEff acc.2.2 k).map (destroyAtt A k)).getD []
      (acc.1 ++ ev, acc.2.1 ++ applyAtt A k n, setEff acc.2.2 k (some n))
    else acc
  | _ => acc

/-- Whether key `k` has no truthy value in `next` (step 1). (sec-applyspreadattachments) -/
def gone (next : List (PKey × V)) (k : Nat) : Bool := !((getP next (.att k)).map A.truthy).getD false

/-- ApplySpreadAttachments(el, next, previous, effects) (sec-applyspreadattachments) followed by
    the flush: step 1 destroys the effects whose key has no truthy value in `next`, step 2 runs
    `stepSpread` for the properties of `next` in order; the events are the cleanups, in the order
    in which they ran, then the calls of the new effects. -/
def spreadAtt (next : List (PKey × V)) (prev : Option (List (PKey × V))) (effs : Effs V) :
    List (AttEv V) × Effs V :=
  let ev1 := effs.flatMap (fun (k, v) => if gone A next k then ((v.map (destroyAtt A k)).getD []) else [])
  let effs1 := effs.map (fun (k, v) => if gone A next k then (k, none) else (k, v))
  let r := next.foldl (stepSpread A prev) (ev1, [], effs1)
  (r.1 ++ r.2.1, r.2.2)

/-- The runs of ApplySpreadAttachments for the successive merged objects of an element
    (sec-attach-spread): the first time `previous` is undefined. -/
def spreadRun : Option (List (PKey × V)) → Effs V → List (List (PKey × V)) → List (AttEv V)
  | _, _, [] => []
  | prev, effs, o :: os =>
    let r := spreadAtt A o prev effs
    r.1 ++ spreadRun (some o) r.2 os

/-- The props object of a component instance (sec-createcomponentprops): the String-keyed props,
    then one property under a new attachment key for each attach tag of the component tag, in order
    (attach.component.prop); `base` numbers the keys of this instance. -/
def compProps (props : List (String × V)) (base : Nat) (atts : List V) : List (PKey × V) :=
  props.map (fun (n, v) => (.str n, v)) ++ (atts.zipIdx base).map (fun (v, i) => (.att i, v))

theorem att_fold (atts : List V) : ∀ (b : Nat) (ev calls : List (AttEv V)) (effs : Effs V),
    (∀ p ∈ effs, p.1 < b) →
    (((atts.zipIdx b).map (fun (v, i) => (PKey.att i, v))).foldl (stepSpread A none)
        (ev, calls, effs)).1 = ev ∧
    (((atts.zipIdx b).map (fun (v, i) => (PKey.att i, v))).foldl (stepSpread A none)
        (ev, calls, effs)).2.1 = calls ++ (atts.zipIdx b).flatMap (fun (v, i) => applyAtt A i v) := by
  induction atts with
  | nil => intro b ev calls effs _; simp
  | cons a as ih =>
    intro b ev calls effs h
    have hf : effs.find? (·.1 = b) = none := by
      rw [List.find?_eq_none]
      intro p hp
      have := h p hp
      simp; omega
    have ha : effs.any (·.1 == b) = false := by
      rw [List.any_eq_false]
      intro p hp
      have := h p hp
      simp; omega
    simp only [List.zipIdx_cons, List.map_cons, List.foldl_cons, List.flatMap_cons]
    rw [show stepSpread A none (ev, calls, effs) (PKey.att b, a) =
        (ev, calls ++ applyAtt A b a, effs ++ [(b, some a)]) by
      simp [stepSpread, lookupEff, setEff, hf, ha]]
    have := ih (b + 1) ev (calls ++ applyAtt A b a) (effs ++ [(b, some a)]) (by
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · have := h p hp; omega
      · simp)
    refine ⟨this.1, ?_⟩
    rw [this.2]
    simp

/-- **Attachments on components are applied by the spread** (attach.component.prop,
    attach.component.spread, attach.key, attach.call): when a component spreads its props object
    onto an element, the first ApplySpreadAttachments calls the value of each attach tag of the
    component tag that is truthy, with the element, in the order of the attach tags; no String-keyed
    prop is applied as an attachment, and no cleanup runs. -/
theorem component_attach_first (props : List (String × V)) (base : Nat) (atts : List V) :
    (spreadAtt A (compProps props base atts) none []).1 =
      (atts.zipIdx base).flatMap (fun (v, i) => applyAtt A i v) := by
  simp only [spreadAtt, compProps, List.flatMap_nil, List.map_nil, List.foldl_append]
  have hn : ∀ acc, (props.map (fun (n, v) => (PKey.str n, v))).foldl (stepSpread A none) acc = acc := by
    intro acc
    induction props generalizing acc with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, List.foldl_cons]; exact ih _
  rw [hn]
  have := att_fold A atts base [] [] [] (by simp)
  rw [this.1, this.2]
  simp

/-- Step 2.b of ApplySpreadAttachments for one property whose value is strictly equal to the previous
    one does nothing (a lemma: it unfolds the condition of step 2.b; `spread_stable` is the
    property of the whole algorithm). -/
theorem spread_same (k : Nat) (n o : V) (prev : List (PKey × V)) (hprev : getP prev (.att k) = some o)
    (heq : A.strictEq n o = true) (acc : SA V) :
    stepSpread A (some prev) acc (.att k, n) = acc := by
  simp [stepSpread, hprev, heq]

/-! ## Stability of attachments whose values do not change -/

/-- Whether a property key is an attachment key (sec-attachment-keys). -/
def PKey.isAtt : PKey → Bool
  | .att _ => true
  | _ => false

/-- The properties of an object under attachment keys, in order: the only properties that
    ApplySpreadAttachments reads (sec-applyspreadattachments steps 1 and 2). -/
def attProps (o : List (PKey × V)) : List (PKey × V) := o.filter (fun p => p.1.isAtt)

/-- The live entries of `effects` hold the values that `o` has under their keys: the state that
    ApplySpreadAttachments leaves after it applied `o` (sec-applyspreadattachments). -/
def Synced (o : List (PKey × V)) (effs : Effs V) : Prop :=
  ∀ k v, (k, some v) ∈ effs → getP o (.att k) = some v

theorem getP_att (k : Nat) : ∀ o : List (PKey × V), getP o (.att k) = getP (attProps o) (.att k)
  | [] => rfl
  | (q, w) :: o => by
    have ih := getP_att k o
    cases q with
    | att j =>
      by_cases h : j = k
      · subst h; simp [getP, attProps, PKey.isAtt]
      · simp only [getP, attProps, PKey.isAtt, List.filter_cons_of_pos, List.find?_cons] at ih ⊢
        simp [h, ih]
    | sym j => simp only [getP, attProps, PKey.isAtt] at ih ⊢; simp [ih]
    | str s => simp only [getP, attProps, PKey.isAtt] at ih ⊢; simp [ih]

theorem getP_of_mem : ∀ (o : List (PKey × V)), (o.map Prod.fst).Nodup → ∀ {k : PKey} {n : V},
    (k, n) ∈ o → getP o k = some n
  | [], _, _, _, h => by simp at h
  | (q, w) :: o, hnd, k, n, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [getP]
    · have hq : q ≠ k := by
        rintro rfl
        exact hnd.1 ⟨(q, n), h, rfl⟩
      have := getP_of_mem o hnd.2 h
      simp only [getP, List.find?_cons] at this ⊢
      simp [hq, this]

theorem getP_att_of_mem (o : List (PKey × V)) (hnd : ((attProps o).map Prod.fst).Nodup) {k : Nat}
    {n : V} (h : (PKey.att k, n) ∈ o) : getP o (.att k) = some n := by
  rw [getP_att]
  exact getP_of_mem _ hnd (List.mem_filter.mpr ⟨h, rfl⟩)

theorem mem_setEff {effs : Effs V} {k : Nat} {v : Option V} {p : Nat × Option V}
    (h : p ∈ setEff effs k v) : p ∈ effs ∨ p = (k, v) := by
  unfold setEff at h
  split at h
  · simp only [List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    by_cases hk : q.1 = k
    · simp [hk]
    · simp [hk, hq]
  · simp only [List.mem_append, List.mem_singleton] at h
    exact h

theorem lookupEff_mem {effs : Effs V} {k : Nat} {v : V} (h : lookupEff effs k = some v) :
    (k, some v) ∈ effs := by
  unfold lookupEff at h
  cases hf : effs.find? (·.1 = k) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.bind_some] at h
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [decide_eq_true_eq] at hk
    obtain ⟨k', w⟩ := p
    simp only at hk h
    subst hk h
    exact hm

/-- Step 2 of a recomputation for the properties of `o'`, when every value under an attachment key
    is the one of the previous object: no cleanup and no call, and the entries stay in sync. -/
theorem fold_stable (hrefl : ∀ v, A.truthy v = true → A.strictEq v v = true) (o o' : List (PKey × V))
    (hnd : ((attProps o').map Prod.fst).Nodup) (hsame : attProps o' = attProps o) :
    ∀ (rest : List (PKey × V)) (calls : List (AttEv V)) (effs : Effs V), (∀ p ∈ rest, p ∈ o') →
      Synced o' effs →
      (rest.foldl (stepSpread A (some o)) ([], calls, effs)).1 = [] ∧
      (rest.foldl (stepSpread A (some o)) ([], calls, effs)).2.1 = calls ∧
      Synced o' (rest.foldl (stepSpread A (some o)) ([], calls, effs)).2.2
  | [], calls, effs, _, hs => ⟨rfl, rfl, hs⟩
  | (q, n) :: rest, calls, effs, hin, hs => by
    have hin' : ∀ p ∈ rest, p ∈ o' := fun p hp => hin p (List.mem_cons_of_mem _ hp)
    simp only [List.foldl_cons]
    cases q with
    | sym j => exact fold_stable hrefl o o' hnd hsame rest calls effs hin' hs
    | str s => exact fold_stable hrefl o o' hnd hsame rest calls effs hin' hs
    | att k =>
      have hn' : getP o' (.att k) = some n := getP_att_of_mem o' hnd (hin _ List.mem_cons_self)
      have hn : getP o (.att k) = some n := by rw [getP_att, ← hsame, ← getP_att]; exact hn'
      by_cases ht : A.truthy n = true
      · have hst : stepSpread A (some o) ([], calls, effs) (.att k, n) = ([], calls, effs) := by
          simp [stepSpread, hn, hrefl n ht]
        rw [hst]
        exact fold_stable hrefl o o' hnd hsame rest calls effs hin' hs
      · have hd : ((lookupEff effs k).map (destroyAtt A k)).getD [] = [] := by
          cases hl : lookupEff effs k with
          | none => rfl
          | some w =>
            have := hs k w (lookupEff_mem hl)
            rw [hn'] at this
            cases this
            simp [destroyAtt, ht]
        have ha : applyAtt A k n = [] := by simp [applyAtt, ht]
        have hs' : Synced o' (setEff effs k (some n)) := by
          intro k2 w hm
          rcases mem_setEff hm with hm | hm
          · exact hs k2 w hm
          · simp only [Prod.mk.injEq, Option.some.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            exact hn'
        have hst : stepSpread A (some o) ([], calls, effs) (.att k, n) =
            ([], calls, setEff effs k (some n)) ∨
            stepSpread A (some o) ([], calls, effs) (.att k, n) = ([], calls, effs) := by
          simp only [stepSpread, hn, hd, ha, List.append_nil]
          split <;> simp
        rcases hst with hst | hst <;> rw [hst]
        · exact fold_stable hrefl o o' hnd hsame rest calls _ hin' hs'
        · exact fold_stable hrefl o o' hnd hsame rest calls effs hin' hs

/-- **Unchanged attachment values are not applied again** (attach.key.update,
    attach.component.stable): when ApplySpreadAttachments has applied the object `o` (so the
    entries of `effects` are in sync with it) and the merged object is recomputed as `o'`, whose
    properties under attachment keys are those of `o` (any String-keyed or other Symbol-keyed
    property may differ), then step 1 cleans nothing up and step 2 calls nothing, provided
    IsStrictlyEqual is reflexive on the truthy values (it is on every value but NaN, which is
    falsy); the entries stay in sync with `o'`. -/
theorem spread_stable (hrefl : ∀ v, A.truthy v = true → A.strictEq v v = true)
    (o o' : List (PKey × V)) (effs : Effs V) (hs : Synced o effs)
    (hnd : ((attProps o').map Prod.fst).Nodup) (hsame : attProps o' = attProps o) :
    (spreadAtt A o' (some o) effs).1 = [] ∧ Synced o' (spreadAtt A o' (some o) effs).2 := by
  have hg : ∀ k, getP o' (.att k) = getP o (.att k) := by
    intro k; rw [getP_att, hsame, ← getP_att]
  have h1 : effs.flatMap (fun (kv : Nat × Option V) =>
      if gone A o' kv.1 then ((kv.2.map (destroyAtt A kv.1)).getD []) else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    rintro ⟨k, v⟩ hm
    simp only
    split
    · rename_i hgone
      cases v with
      | none => rfl
      | some w =>
        have := hs k w hm
        simp only [gone, hg, this, Option.map_some, Option.getD_some,
          Bool.not_eq_eq_eq_not, Bool.not_true] at hgone
        simp [destroyAtt, hgone]
    · rfl
  have h2 : Synced o' (effs.map (fun (kv : Nat × Option V) =>
      if gone A o' kv.1 then (kv.1, none) else (kv.1, kv.2))) := by
    intro k w hm
    simp only [List.mem_map] at hm
    obtain ⟨⟨k1, v1⟩, hm1, he⟩ := hm
    simp only at he
    split at he
    · simp at he
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [hg]; exact hs k1 w hm1
  have := fold_stable A hrefl o o' hnd hsame o' [] _ (fun p hp => hp) h2
  simp only [spreadAtt]
  rw [h1]
  exact ⟨by rw [this.1, this.2.1]; rfl, this.2.2⟩

/-- After a first application, the entries of `effects` are in sync with the object
    (sec-applyspreadattachments, with previous undefined). -/
theorem first_synced (o : List (PKey × V)) (hnd : ((attProps o).map Prod.fst).Nodup) :
    Synced o (spreadAtt A o none []).2 := by
  have key : ∀ (rest : List (PKey × V)) (acc : SA V), (∀ p ∈ rest, p ∈ o) →
      (∀ k w, (k, some w) ∈ acc.2.2 → (PKey.att k, w) ∈ o) →
      ∀ k w, (k, some w) ∈ (rest.foldl (stepSpread A none) acc).2.2 → (PKey.att k, w) ∈ o := by
    intro rest
    induction rest with
    | nil => intro acc _ h; exact h
    | cons p rest ih =>
      intro acc hin h
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hin q (List.mem_cons_of_mem _ hq))
      obtain ⟨q, n⟩ := p
      cases q with
      | att j =>
        intro k w hm
        simp only [stepSpread, ite_true] at hm
        rcases mem_setEff hm with hm | hm
        · exact h k w hm
        · simp only [Prod.mk.injEq, Option.some.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact hin _ List.mem_cons_self
      | sym j => exact h
      | str s => exact h
  intro k w hm
  have := key o ([], [], []) (fun p hp => hp) (by simp) k w (by simpa [spreadAtt] using hm)
  exact getP_att_of_mem o hnd this

theorem spreadRun_stable (hrefl : ∀ v, A.truthy v = true → A.strictEq v v = true)
    (o0 : List (PKey × V)) (hnd : ((attProps o0).map Prod.fst).Nodup) :
    ∀ (os : List (List (PKey × V))) (prev : List (PKey × V)) (effs : Effs V),
      attProps prev = attProps o0 → Synced prev effs → (∀ o ∈ os, attProps o = attProps o0) →
      spreadRun A (some prev) effs os = []
  | [], _, _, _, _, _ => rfl
  | o :: os, prev, effs, hp, hs, hos => by
    have ho := hos o List.mem_cons_self
    have hnd' : ((attProps o).map Prod.fst).Nodup := by rw [ho]; exact hnd
    have := spread_stable A hrefl prev o effs hs hnd' (by rw [ho, hp])
    simp only [spreadRun, this.1, List.nil_append]
    exact spreadRun_stable hrefl o0 hnd os o _ ho this.2 (fun o2 h2 => hos o2 (List.mem_cons_of_mem _ h2))

theorem attProps_compProps (props : List (String × V)) (base : Nat) (atts : List V) :
    attProps (compProps props base atts) = (atts.zipIdx base).map (fun (v, i) => (PKey.att i, v)) := by
  simp only [attProps, compProps, List.filter_append]
  have h1 : (props.map (fun (nv : String × V) => (PKey.str nv.1, nv.2))).filter
      (fun p => p.1.isAtt) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map] at hp
    obtain ⟨_, _, rfl⟩ := hp; simp [PKey.isAtt]
  have h2 : ((atts.zipIdx base).map (fun (vi : V × Nat) => (PKey.att vi.2, vi.1))).filter
      (fun p => p.1.isAtt) = (atts.zipIdx base).map (fun (vi : V × Nat) => (PKey.att vi.2, vi.1)) := by
    rw [List.filter_eq_self]; intro p hp; simp only [List.mem_map] at hp
    obtain ⟨_, _, rfl⟩ := hp; simp [PKey.isAtt]
  rw [h1, h2]; rfl

theorem nodup_att_keys (atts : List V) : ∀ base : Nat,
    (((atts.zipIdx base).map (fun (v, i) => (PKey.att i, v))).map Prod.fst).Nodup := by
  induction atts with
  | nil => intro base; simp
  | cons a as ih =>
    intro base
    simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih (base + 1)⟩
    rintro ⟨_, ⟨⟨v, i⟩, hm, rfl⟩, he⟩
    simp only [PKey.att.injEq] at he
    have := (List.mem_zipIdx hm).1
    omega

/-- **Attach tags on a component are stable** (attach.component.stable, attach.component.spread,
    attach.key.update): when a component spreads its props onto an element and its props change
    any number of times while the values of its attach tags stay the same (no signal read by their
    expressions changed, so the props object keeps the same values under the same attachment keys,
    attach.component.prop), the attachments are called by the first ApplySpreadAttachments only:
    every later recomputation of the merged object cleans nothing up and calls nothing. -/
theorem component_attach_stable (hrefl : ∀ v, A.truthy v = true → A.strictEq v v = true)
    (p0 : List (String × V)) (ps : List (List (String × V))) (base : Nat) (atts : List V) :
    spreadRun A none [] ((p0 :: ps).map (fun p => compProps p base atts)) =
      (atts.zipIdx base).flatMap (fun (v, i) => applyAtt A i v) := by
  have hnd : ((attProps (compProps p0 base atts)).map Prod.fst).Nodup := by
    rw [attProps_compProps]; exact nodup_att_keys atts base
  simp only [List.map_cons, spreadRun]
  rw [spreadRun_stable A hrefl (compProps p0 base atts) hnd _ _ _ rfl
    (first_synced A _ hnd) (by
      intro o ho
      simp only [List.mem_map] at ho
      obtain ⟨p, _, rfl⟩ := ho
      rw [attProps_compProps, attProps_compProps]),
    component_attach_first, List.append_nil]

end SvelteRender.Integ
