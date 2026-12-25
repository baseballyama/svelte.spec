/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-03": the calls of `updL` on the node store
  (the reference model of the renderer contract, sec-renderer-objects).

  * `attr_ops`: the attribute calls of an element leave exactly the attributes of its new items;
  * `updT_ref`, `updL_ref`: the calls are valid and leave the store showing the mounted trees that
    `updL` returns, under `p`, in order, and change no other node;
  * `erase_updL`: these are the new trees; `updL_pos`: their nodes are old nodes or new ones.
-/
import SvelteElements.Pkg22CustomRenderers03
import SvelteElements.RendererInt

namespace SvelteElements.Pkg22CustomRenderers03

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Prog Store Rec Kind)
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf otherCaseOn)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (cfg : Cfg V)

/-! ## Running calls on the store -/

/-- A list of calls on the reference store: none when a call is not valid. -/
def run : List (Call V) → Store Nat V → Nat → Option (Store Nat V × Nat)
  | [], B, len => some (B, len)
  | .create _ k :: cs, B, len => run cs (B.alloc len k.kind) (len + 1)
  | .setText x s :: cs, B, len => if B.hasType x [.text] then run cs (B.setText x s) len else none
  | .setAttr x k v :: cs, B, len =>
    if B.hasType x [.element] then run cs (B.setAttribute x k v) len else none
  | .remAttr x k :: cs, B, len =>
    if B.hasType x [.element] then run cs (B.removeAttribute x k) len else none
  | .insert p x :: cs, B, len =>
    if B.okInsert p x none then run cs (B.insert p x none) len else none
  | .remove x :: cs, B, len =>
    if B.hasType x [.fragment, .element, .text, .comment] then run cs (B.remove x) len else none

/-- `run` is the reference semantics of the program of the calls. -/
theorem execRef_toProg (next : Prog V) : ∀ (cs : List (Call V)) (B : Store Nat V) (len : Nat),
    execRef (toProg cs next) B len = (run cs B len).bind fun q => execRef next q.1 q.2
  | [], B, len => rfl
  | .create _ k :: cs, B, len => by simp only [toProg, execRef, run]; exact execRef_toProg next cs _ _
  | .setText x s :: cs, B, len => by
    simp only [toProg, execRef, run]; split
    · exact execRef_toProg next cs _ _
    · rfl
  | .setAttr x k v :: cs, B, len => by
    simp only [toProg, execRef, run]; split
    · exact execRef_toProg next cs _ _
    · rfl
  | .remAttr x k :: cs, B, len => by
    simp only [toProg, execRef, run]; split
    · exact execRef_toProg next cs _ _
    · rfl
  | .insert p x :: cs, B, len => by
    simp only [toProg, execRef, run]; split
    · exact execRef_toProg next cs _ _
    · rfl
  | .remove x :: cs, B, len => by
    simp only [toProg, execRef, run]; split
    · exact execRef_toProg next cs _ _
    · rfl

theorem run_append : ∀ (a b : List (Call V)) (B : Store Nat V) (len : Nat),
    run (a ++ b) B len = (run a B len).bind fun q => run b q.1 q.2
  | [], b, B, len => rfl
  | .create _ k :: cs, b, B, len => by
    simp only [List.cons_append, run]; exact run_append cs b _ _
  | .setText x s :: cs, b, B, len => by
    simp only [List.cons_append, run]; split
    · exact run_append cs b _ _
    · rfl
  | .setAttr x k v :: cs, b, B, len => by
    simp only [List.cons_append, run]; split
    · exact run_append cs b _ _
    · rfl
  | .remAttr x k :: cs, b, B, len => by
    simp only [List.cons_append, run]; split
    · exact run_append cs b _ _
    · rfl
  | .insert p x :: cs, b, B, len => by
    simp only [List.cons_append, run]; split
    · exact run_append cs b _ _
    · rfl
  | .remove x :: cs, b, B, len => by
    simp only [List.cons_append, run]; split
    · exact run_append cs b _ _
    · rfl

/-! ## Attribute lists -/

theorem gset (k j : String) (v : V) : ∀ (as : List (String × V)),
    getAttr j (setAttr k v as) = if k = j then some v else getAttr j as
  | [] => by by_cases h : k = j <;> simp [setAttr, getAttr, h]
  | (k', v') :: as => by
    simp only [setAttr]
    by_cases h1 : k' = k
    · subst h1; by_cases h : k' = j <;> simp [getAttr, h]
    · simp only [h1, ite_false, getAttr, gset k j v as]
      by_cases h2 : k' = j
      · subst h2; simp [Ne.symm h1]
      · simp [h2]

theorem grem (k j : String) : ∀ (as : List (String × V)),
    getAttr j (remAttr k as) = if k = j then none else getAttr j as
  | [] => by simp [remAttr, getAttr]
  | (k', v') :: as => by
    simp only [remAttr]
    by_cases h1 : k' = k
    · subst h1
      simp only [ite_true, grem k' j as, getAttr]
      by_cases h : k' = j <;> simp [h]
    · simp only [h1, ite_false, getAttr, grem k j as]
      by_cases h2 : k' = j
      · subst h2; simp [Ne.symm h1]
      · simp [h2]

/-- The names of attribute items are distinct. -/
def Keyed (as : List (String × V)) : Prop := (as.map (·.1)).Nodup

theorem oget_of_mem {as : List (String × V)} (h : Keyed as) {k : String} {v : V} (hm : (k, v) ∈ as) :
    oget as k = some v := by
  induction as with
  | nil => simp at hm
  | cons p as ih =>
    unfold Keyed at h
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hm with e | hm
    · subst e; simp [oget]
    · have : p.1 ≠ k := fun e => h.1 (e ▸ List.mem_map.mpr ⟨(k, v), hm, rfl⟩)
      simp [oget, this, ih h.2 hm]

theorem mem_of_oget {as : List (String × V)} {k : String} {v : V} (h : oget as k = some v) : (k, v) ∈ as := by
  induction as with
  | nil => simp [oget] at h
  | cons p as ih =>
    simp only [oget] at h
    by_cases e : p.1 = k
    · subst e; simp at h; subst h; simp
    · simp [e] at h; exact List.mem_cons_of_mem _ (ih h)

theorem ohas_iff {as : List (String × V)} {k : String} : ohas as k = true ↔ ∃ v, oget as k = some v := by
  constructor
  · intro h
    cases hg : oget as k with
    | some v => exact ⟨v, rfl⟩
    | none =>
      exfalso
      induction as with
      | nil => simp [ohas] at h
      | cons p as ih =>
        simp only [oget] at hg
        by_cases e : p.1 = k
        · simp [e] at hg
        · simp only [ohas, List.any_cons, beq_iff_eq, e, Bool.or_eq_true, false_or] at h
          simp [e] at hg
          exact ih (by simpa [ohas, e] using h) hg
  · rintro ⟨v, h⟩
    simp only [ohas, List.any_eq_true, beq_iff_eq]
    exact ⟨_, mem_of_oget h, rfl⟩

theorem oget_none_iff {as : List (String × V)} {k : String} : oget as k = none ↔ k ∉ as.map (·.1) := by
  constructor
  · intro h hm
    obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
    have : ohas as k = true := by simp only [ohas, List.any_eq_true, beq_iff_eq]; exact ⟨p, hp, e⟩
    obtain ⟨v, hv⟩ := ohas_iff.mp this
    rw [h] at hv; cases hv
  · intro h
    cases hg : oget as k with
    | none => rfl
    | some v => exact absurd (List.mem_map.mpr ⟨_, mem_of_oget hg, rfl⟩) h

/-- A change on an attribute list. -/
def doOp : AOp V → List (String × V) → List (String × V)
  | .set k v, as => setAttr k v as
  | .rem k, as => remAttr k as

/-- The changes in order. -/
def doOps (os : List (AOp V)) (as : List (String × V)) : List (String × V) := os.foldl (fun a o => doOp o a) as

theorem doOps_append (a b : List (AOp V)) (as : List (String × V)) :
    doOps (a ++ b) as = doOps b (doOps a as) := by simp [doOps, List.foldl_append]

theorem doOps_other (j : String) : ∀ (os : List (AOp V)) (as : List (String × V)),
    (∀ o ∈ os, o.name ≠ j) → getAttr j (doOps os as) = getAttr j as
  | [], _, _ => rfl
  | o :: os, as, h => by
    show getAttr j (doOps os (doOp o as)) = _
    rw [doOps_other j os _ fun o' ho' => h o' (List.mem_cons_of_mem _ ho')]
    have := h o (List.mem_cons_self)
    cases o with
    | set k v => simp only [AOp.name] at this; simp [doOp, gset, this]
    | rem k => simp only [AOp.name] at this; simp [doOp, grem, this]

theorem opOf_name {old : List (String × V)} {p : String × V} : ∀ o ∈ opOf cfg old p, o.name = p.1 := by
  intro o ho
  unfold opOf at ho
  split at ho
  · split at ho <;> simp at ho; subst ho; rfl
  · split at ho
    · split at ho <;> simp at ho; subst ho; rfl
    · simp at ho; subst ho; rfl

/-- What `cfg.same` must satisfy: two values that count as the same are the same value. -/
def SameOK : Prop := ∀ a b, cfg.same a b = true → a = b

theorem opOf_effect (hs : SameOK cfg) (old : List (String × V)) (p : String × V) (as : List (String × V))
    (ha : getAttr p.1 as = want cfg old p.1) :
    getAttr p.1 (doOps (opOf cfg old p) as) = if cfg.C.nullish p.2 then none else some p.2 := by
  unfold opOf
  by_cases hn : cfg.C.nullish p.2 = true
  · simp only [hn, ite_true]
    split
    · simp [doOps, doOp, grem]
    · rename_i h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at h
      simpa [doOps, ha] using h.1
  · simp only [hn, Bool.false_eq_true, ite_false]
    cases hw : want cfg old p.1 with
    | none => simp [doOps, doOp, gset]
    | some v0 =>
      simp only
      split
      · rename_i h; rw [hs _ _ h] at hw; simp [doOps, ha, hw]
      · simp [doOps, doOp, gset]

theorem flat_effect (hs : SameOK cfg) (old : List (String × V)) (j : String) :
    ∀ (new : List (String × V)) (as : List (String × V)), Keyed new →
      (ohas new j = true → getAttr j as = want cfg old j) →
      getAttr j (doOps (new.flatMap (opOf cfg old)) as) = if ohas new j then want cfg new j else getAttr j as
  | [], as, _, _ => by simp [doOps, ohas]
  | p :: new, as, hk, ha => by
    unfold Keyed at hk
    rw [List.map_cons, List.nodup_cons] at hk
    rw [List.flatMap_cons, doOps_append]
    by_cases e : p.1 = j
    · subst e
      have hno : ohas new p.1 = false := by
        cases h : ohas new p.1 with
        | false => rfl
        | true =>
          obtain ⟨v, hv⟩ := ohas_iff.mp h
          exact absurd (List.mem_map.mpr ⟨_, mem_of_oget hv, rfl⟩) hk.1
      rw [flat_effect hs old p.1 new _ hk.2 (by simp [hno]), hno]
      have hh : ohas (p :: new) p.1 = true := by simp [ohas]
      rw [ite_eq_right (by simp), ite_eq_left hh, opOf_effect cfg hs old p as (ha hh)]
      simp only [want, oget, beq_self_eq_true, ite_true, Option.filter]
      by_cases hn : cfg.C.nullish p.2 = true <;> simp [hn]
    · have h1 : getAttr j (doOps (opOf cfg old p) as) = getAttr j as :=
        doOps_other j _ _ fun o ho => by rw [opOf_name cfg o ho]; exact e
      have hh : ohas (p :: new) j = ohas new j := by simp [ohas, e]
      have hw : want cfg (p :: new) j = want cfg new j := by simp [want, oget, e]
      rw [flat_effect hs old j new _ hk.2 (by rw [h1, ← hh]; exact ha), h1, hh, hw]

/-- **The attribute calls leave the attributes of the new items** (renderer.attr.update,
    renderer.attr.nullish): when an element has the attributes of `old`, then after the changes `ops`
    it has, for each name, the value of its item in `new`, and no attribute where the item is absent
    or nullish. -/
theorem attr_ops (hs : SameOK cfg) (old new : List (String × V)) (hk : Keyed new) (as : List (String × V))
    (ha : ∀ j, getAttr j as = want cfg old j) (j : String) :
    getAttr j (doOps (ops cfg old new) as) = want cfg new j := by
  unfold ops
  rw [doOps_append]
  have hrem : ∀ (ks : List String) (as : List (String × V)),
      getAttr j (doOps (ks.map AOp.rem) as) = if j ∈ ks then none else getAttr j as := by
    intro ks
    induction ks with
    | nil => intro as; simp [doOps]
    | cons k ks ih =>
      intro as
      show getAttr j (doOps (ks.map AOp.rem) (remAttr k as)) = _
      rw [ih, grem]
      by_cases h : j ∈ ks
      · simp [h]
      · by_cases e : k = j
        · simp [e]
        · simp [h, e, Ne.symm e]
  have hm : j ∈ ((old.map (·.1)).filter fun k => !ohas new k && (want cfg old k).isSome) ↔
      ohas new j = false ∧ (want cfg old j).isSome = true := by
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    constructor
    · exact fun h => h.2
    · refine fun h => ⟨?_, h⟩
      cases hg : oget old j with
      | none => simp [want, hg] at h
      | some v => exact List.mem_map.mpr ⟨_, mem_of_oget hg, rfl⟩
  rw [flat_effect cfg hs old j new _ hk (by
    intro hh
    rw [hrem, ite_eq_right (by rw [hm]; simp [hh]), ha])]
  split
  · rfl
  · rename_i hh
    have hh : ohas new j = false := by simpa using hh
    have hwn : want cfg new j = none := by
      cases hg : oget new j with
      | none => simp [want, hg]
      | some v => rw [ohas_iff.mpr ⟨v, hg⟩] at hh; cases hh
    rw [hrem, hwn]
    split
    · rfl
    · rename_i h
      rw [hm] at h
      rw [ha]
      simpa [hh] using h

/-! ## Mounted trees on the store -/

mutual
/-- **The store shows a mounted node** under the parent `par` (sec-custom-renderer-nodes): its variable
    is a text with the text, a comment with the data, or an element with exactly the name of the tree,
    an attribute for each item that is not nullish, with the value itself, and the children of the
    tree in order. -/
def Lays (st : Store Nat V) (par : Nat) : T V Nat → Prop
  | .text _ x s => st x = some ⟨.text s, [], some par⟩
  | .comment _ x _ d => st x = some ⟨.comment d, [], some par⟩
  | .elem _ x n as cs => (∃ as0, st x = some ⟨.element n as0, cs.map T.at, some par⟩ ∧
      ∀ j, getAttr j as0 = want cfg as j) ∧ LaysL st x cs
/-- `Lays` for each node of a list. -/
def LaysL (st : Store Nat V) (par : Nat) : List (T V Nat) → Prop
  | [] => True
  | t :: ts => Lays st par t ∧ LaysL st par ts
end

mutual
theorem lays_frame {st st' : Store Nat V} : ∀ (t : T V Nat) (par : Nat), Lays cfg st par t →
    (∀ y ∈ posT t, st' y = st y) → Lays cfg st' par t
  | .text _ x s, par, h, he => by simp only [Lays] at h ⊢; rw [he x (by simp [posT])]; exact h
  | .comment _ x _ d, par, h, he => by simp only [Lays] at h ⊢; rw [he x (by simp [posT])]; exact h
  | .elem _ x n as cs, par, h, he => by
    simp only [Lays] at h ⊢
    rw [he x (by simp [posT])]
    exact ⟨h.1, laysL_frame cs x h.2 fun y hy => he y (by simp [posT, hy])⟩
theorem laysL_frame {st st' : Store Nat V} : ∀ (ts : List (T V Nat)) (par : Nat), LaysL cfg st par ts →
    (∀ y ∈ posL ts, st' y = st y) → LaysL cfg st' par ts
  | [], _, _, _ => by simp [LaysL]
  | t :: ts, par, h, he => by
    simp only [LaysL] at h ⊢
    exact ⟨lays_frame t par h.1 fun y hy => he y (by simp [posL, hy]),
      laysL_frame ts par h.2 fun y hy => he y (by simp [posL, hy])⟩
end

theorem laysL_append {st : Store Nat V} {par : Nat} : ∀ (a b : List (T V Nat)),
    LaysL cfg st par (a ++ b) ↔ LaysL cfg st par a ∧ LaysL cfg st par b
  | [], b => by simp [LaysL]
  | t :: a, b => by simp [LaysL, laysL_append a b, and_assoc]

theorem lays_rec {st : Store Nat V} {par : Nat} : ∀ (t : T V Nat), Lays cfg st par t →
    ∃ r, st t.at = some r ∧ r.parent = some par ∧ r.kind.type ≠ .fragment
  | .text _ x s, h => ⟨_, h, rfl, by simp [Kind.type]⟩
  | .comment _ x _ d, h => ⟨_, h, rfl, by simp [Kind.type]⟩
  | .elem _ x n as cs, h => by obtain ⟨⟨as0, h, _⟩, _⟩ := h; exact ⟨_, h, rfl, by simp [Kind.type]⟩

mutual
/-- The items of every element of a tree have distinct names. -/
def Wf {P : Type} : T V P → Prop
  | .elem _ _ _ as cs => Keyed as ∧ WfL cs
  | _ => True
/-- `Wf` for a list. -/
def WfL {P : Type} : List (T V P) → Prop
  | [] => True
  | t :: ts => Wf t ∧ WfL ts
end

/-! ## Positions -/

theorem posL_append (a b : List (T V Nat)) : posL (a ++ b) = posL a ++ posL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [posL, ih, List.append_assoc]

theorem at_mem (t : T V Nat) : t.at ∈ posT t := by cases t <;> simp [T.at, posT]

theorem map_at_sub : ∀ (ts : List (T V Nat)), ∀ y ∈ ts.map T.at, y ∈ posL ts
  | [], y, h => by simp at h
  | t :: ts, y, h => by
    simp only [List.map_cons, List.mem_cons] at h
    simp only [posL, List.mem_append]
    rcases h with rfl | h
    · exact .inl (at_mem t)
    · exact .inr (map_at_sub ts y h)

/-- What `pick` returns: nothing and the same list, or a node that can be kept, taken out of the
    list. -/
theorem pick_spec (t : T V Unit) : ∀ (av : List (T V Nat)),
    ((pick cfg t av).1 = none ∧ (pick cfg t av).2 = av ∧ ∀ o ∈ av, compat cfg o t = false) ∨
      ∃ a o b, av = a ++ o :: b ∧ pick cfg t av = (some o, a ++ b) ∧ compat cfg o t = true ∧
        ∀ u ∈ a, compat cfg u t = false
  | [] => .inl ⟨rfl, rfl, by simp⟩
  | u :: us => by
    simp only [pick]
    by_cases h : compat cfg u t = true
    · exact .inr ⟨[], u, us, rfl, by simp [h], h, by simp⟩
    · have h' : compat cfg u t = false := by simpa using h
      rcases pick_spec t us with ⟨h1, h2, h3⟩ | ⟨a, o, b, h1, h2, h3, h4⟩
      · refine .inl ⟨by simp [h', h1], by simp [h', h2], fun o ho => ?_⟩
        rcases List.mem_cons.mp ho with rfl | ho
        · exact h'
        · exact h3 o ho
      · refine .inr ⟨u :: a, o, b, by simp [h1], by simp [h', h2], h3, fun o' ho => ?_⟩
        rcases List.mem_cons.mp ho with rfl | ho
        · exact h'
        · exact h4 o' ho

/-- The kept node as a list. -/
def optL : Option (T V Nat) → List (T V Nat)
  | none => []
  | some o => [o]

theorem pick_perm (t : T V Unit) (av : List (T V Nat)) :
    (posL av).Perm (posL (optL (pick cfg t av).1) ++ posL (pick cfg t av).2) := by
  rcases pick_spec cfg t av with ⟨h1, h2, _⟩ | ⟨a, o, b, h1, h2, _, _⟩
  · rw [h1, h2]; simp [optL, posL]
  · rw [h2, h1]
    simp only [optL, posL, posL_append, List.append_nil]
    exact List.perm_append_comm_assoc _ _ _

mutual
/-- **The nodes of the result of an update** are nodes of the kept tree or new ones, and they are
    distinct. -/
theorem updT_pos : ∀ (t : T V Unit) (p : Nat) (o : Option (T V Nat)) (len : Nat),
    (posL (optL o)).Nodup → (∀ y ∈ posL (optL o), y < len) →
    len ≤ (updT cfg p o t len).len ∧ (posT (updT cfg p o t len).lay).Nodup ∧
      ∀ y ∈ posT (updT cfg p o t len).lay, y ∈ posL (optL o) ∨ (len ≤ y ∧ y < (updT cfg p o t len).len)
  | .text k _ s, p, o, len, _, _ => by
    unfold updT; split
    · simp [posT, optL, posL]
    · simp [posT]
  | .comment k _ m d, p, o, len, _, _ => by
    unfold updT; split
    · simp [posT, optL, posL]
    · simp [posT]
  | .elem k _ n as cs, p, o, len, hnd, hlt => by
    unfold updT; split
    · rename_i x _ as0 cs0
      simp only [optL, posL, posT, List.append_nil, List.nodup_cons, List.mem_cons] at hnd hlt ⊢
      obtain ⟨h1, h2, h3⟩ := updL_pos cs x cs0 len hnd.2 fun y hy => hlt y (.inr hy)
      refine ⟨h1, ⟨fun hx => ?_, h2⟩, fun y hy => ?_⟩
      · rcases h3 x hx with h | h
        · exact hnd.1 h
        · have := hlt x (.inl rfl); omega
      · rcases hy with rfl | hy
        · exact .inl (.inl rfl)
        · rcases h3 y hy with h | h
          · exact .inl (.inr h)
          · exact .inr h
    · simp only [posT, List.nodup_cons, List.mem_cons]
      obtain ⟨h1, h2, h3⟩ := updL_pos cs len [] (len + 1) (by simp [posL]) (by simp [posL])
      refine ⟨by omega, ⟨fun hx => ?_, h2⟩, fun y hy => .inr ?_⟩
      · rcases h3 len hx with h | h
        · simp [posL] at h
        · omega
      · rcases hy with rfl | hy
        · omega
        · rcases h3 y hy with h | h
          · simp [posL] at h
          · omega
/-- `updT_pos` for lists. -/
theorem updL_pos : ∀ (ts : List (T V Unit)) (p : Nat) (av : List (T V Nat)) (len : Nat),
    (posL av).Nodup → (∀ y ∈ posL av, y < len) →
    len ≤ (updL cfg p av ts len).len ∧ (posL (updL cfg p av ts len).lay).Nodup ∧
      ∀ y ∈ posL (updL cfg p av ts len).lay, y ∈ posL av ∨ (len ≤ y ∧ y < (updL cfg p av ts len).len)
  | [], p, av, len, _, _ => by simp [updL, posL]
  | t :: ts, p, av, len, hnd, hlt => by
    have hp := pick_perm cfg t av
    have hnd' := hp.nodup_iff.mp hnd
    rw [List.nodup_append] at hnd'
    have hm := fun y => hp.mem_iff (a := y)
    obtain ⟨a1, a2, a3⟩ := updT_pos t p (pick cfg t av).1 len hnd'.1 fun y hy =>
      hlt y ((hm y).mpr (List.mem_append_left _ hy))
    obtain ⟨b1, b2, b3⟩ := updL_pos ts p (pick cfg t av).2 (updT cfg p (pick cfg t av).1 t len).len
      hnd'.2.1 fun y hy => Nat.lt_of_lt_of_le (hlt y ((hm y).mpr (List.mem_append_right _ hy))) a1
    simp only [updL, posL]
    refine ⟨by omega, ?_, fun y hy => ?_⟩
    · rw [List.nodup_append]
      refine ⟨a2, b2, fun y hy z hz e => ?_⟩
      subst e
      rcases b3 y hz with hb | hb
      · rcases a3 y hy with ha | ha
        · exact hnd'.2.2 y ha y hb rfl
        · have := hlt y ((hm y).mpr (List.mem_append_right _ hb)); omega
      · rcases a3 y hy with ha | ha
        · have := hlt y ((hm y).mpr (List.mem_append_left _ ha)); omega
        · omega
    · rcases List.mem_append.mp hy with hy | hy
      · rcases a3 y hy with h | h
        · exact .inl ((hm y).mpr (List.mem_append_left _ h))
        · exact .inr ⟨h.1, by omega⟩
      · rcases b3 y hy with h | h
        · exact .inl ((hm y).mpr (List.mem_append_right _ h))
        · exact .inr ⟨by omega, h.2⟩
end

mutual
/-- **The result of an update is the new tree**: without the variables, the mounted trees that `updL`
    returns are the trees it was given. -/
theorem erase_updT : ∀ (t : T V Unit) (p : Nat) (o : Option (T V Nat)) (len : Nat),
    erase (updT cfg p o t len).lay = t
  | .text k _ s, p, o, len => by unfold updT; split <;> rfl
  | .comment k _ m d, p, o, len => by unfold updT; split <;> rfl
  | .elem k _ n as cs, p, o, len => by
    unfold updT; split
    · rename_i x _ as0 cs0; simp [erase, erase_updL cs x cs0 len]
    · simp [erase, erase_updL cs len [] (len + 1)]
/-- `erase_updT` for lists. -/
theorem erase_updL : ∀ (ts : List (T V Unit)) (p : Nat) (av : List (T V Nat)) (len : Nat),
    eraseL (updL cfg p av ts len).lay = ts
  | [], p, av, len => rfl
  | t :: ts, p, av, len => by simp [updL, eraseL, erase_updT t, erase_updL ts]
end

/-! ## Single calls -/

theorem ht_of {st : Store Nat V} {x : Nat} {r : Rec Nat V} (h : st x = some r) (ts : List NodeType) :
    st.hasType x ts = ts.contains r.kind.type := by simp [Store.hasType, h]

theorem erase_app (x : Nat) : ∀ (a b : List Nat), x ∉ a → eraseN x (a ++ b) = a ++ eraseN x b
  | [], b, _ => rfl
  | y :: a, b, h => by
    have hy : y ≠ x := fun e => h (e ▸ List.mem_cons_self)
    simp [eraseN, hy, erase_app x a b fun hm => h (List.mem_cons_of_mem _ hm)]

theorem insB_none (c : Nat) : ∀ (l : List Nat), insBefore c none l = l ++ [c]
  | [] => rfl
  | x :: xs => by simp [insBefore, insB_none c xs]

/-- `insert(p, x, null)`: `x` leaves the children of `p` if it was one, and becomes the last one. -/
theorem insert_ref (st : Store Nat V) (p x : Nat) (rx rp : Rec Nat V) (hx : st x = some rx)
    (hk : rx.kind.type ≠ .fragment) (hp : st p = some rp)
    (hpk : rp.kind.type = .element ∨ rp.kind.type = .fragment) (hne : x ≠ p) (ch : List Nat)
    (hpar : (rx.parent = none ∧ ch = rp.children) ∨ (rx.parent = some p ∧ ch = eraseN x rp.children)) :
    st.okInsert p x none = true ∧ ∀ m, st.insert p x none m =
      if m = x then some { rx with parent := some p }
      else if m = p then some { rp with children := ch ++ [x] } else st m := by
  constructor
  · have h1 : st.hasType p [.element, .fragment] = true := by
      rw [ht_of hp]; rcases hpk with h | h <;> rw [h] <;> decide
    have h2 : st.hasType x [.element, .text, .comment] = true := by
      rw [ht_of hx]; cases h : rx.kind.type <;> simp_all
    simp [Store.okInsert, h1, h2, hne]
  · intro m
    rcases hpar with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
    · have hd : st.detach x = st := by
        unfold Store.detach; rw [hx]; cases rx with | mk a b c => simp at h0; subst h0; rfl
      simp only [Store.insert, hd, Store.upd]
      by_cases h1 : m = x
      · subst h1; simp [hne, hx]
      · by_cases h2 : m = p
        · subst h2; simp [h1, hp, insB_none]
        · simp [h1, h2]
    · have hd : st.detach x = (st.upd p fun r => { r with children := eraseN x r.children }).upd x
          fun r => { r with parent := none } := by
        unfold Store.detach; rw [hx]; cases rx with | mk a b c => simp at h0; subst h0; rfl
      simp only [Store.insert, hd, Store.upd]
      by_cases h1 : m = x
      · subst h1; simp [hne, hx]
      · by_cases h2 : m = p
        · subst h2; simp [h1, hp, insB_none]
        · simp [h1, h2]

/-- The attribute calls on the store: they change only the attributes of `x`. -/
theorem ops_ref (x len : Nat) (n : String) (ch : List Nat) (par : Option Nat) :
    ∀ (os : List (AOp V)) (st : Store Nat V) (as : List (String × V)), st x = some ⟨.element n as, ch, par⟩ →
      ∃ st', run (os.map (AOp.call x)) st len = some (st', len) ∧
        st' x = some ⟨.element n (doOps os as), ch, par⟩ ∧ ∀ y, y ≠ x → st' y = st y
  | [], st, as, h => ⟨st, rfl, h, fun _ _ => rfl⟩
  | o :: os, st, as, h => by
    have ht : st.hasType x [.element] = true := by rw [ht_of h]; rfl
    cases o with
    | set k v =>
      obtain ⟨st', h1, h2, h3⟩ := ops_ref x len n ch par os (st.setAttribute x k v) (setAttr k v as)
        (by simp [Store.setAttribute, Store.upd, h, Kind.withAttr])
      refine ⟨st', by simpa [AOp.call, run, ht] using h1, h2, fun y hy => ?_⟩
      rw [h3 y hy]; simp [Store.setAttribute, Store.upd, hy]
    | rem k =>
      obtain ⟨st', h1, h2, h3⟩ := ops_ref x len n ch par os (st.removeAttribute x k) (remAttr k as)
        (by simp [Store.removeAttribute, Store.upd, h, Kind.withoutAttr])
      refine ⟨st', by simpa [AOp.call, run, ht] using h1, h2, fun y hy => ?_⟩
      rw [h3 y hy]; simp [Store.removeAttribute, Store.upd, hy]

/-- Whether the store is empty from `len` on. -/
def Free (st : Store Nat V) (len : Nat) : Prop := ∀ y, len ≤ y → st y = none

/-- The removal of the mounted children that no new node kept. -/
theorem remove_ref (p len : Nat) (acc : List Nat) : ∀ (av : List (T V Nat)) (st : Store Nat V) (r : Rec Nat V)
    (pre : List Nat), st p = some r → r.children = pre ++ (av.map T.at ++ acc) → LaysL cfg st p av →
    (posL av).Nodup → p ∉ posL av → (∀ y ∈ pre, y ∉ posL av) →
    ∃ st', run (av.map fun o => Call.remove o.at) st len = some (st', len) ∧
      st' p = some { r with children := pre ++ acc } ∧ ∀ y, y ≠ p → y ∉ posL av → st' y = st y
  | [], st, r, pre, hp, hc, _, _, _, _ => ⟨st, rfl, by rw [hp]; congr 1; cases r; simp_all, fun _ _ _ => rfl⟩
  | o :: av, st, r, pre, hp, hc, hL, hnd, hpn, hpre => by
    simp only [LaysL] at hL
    simp only [posL, List.nodup_append, List.mem_append, not_or] at hnd hpn hpre ⊢
    obtain ⟨rx, hx, hpar, hk⟩ := lays_rec cfg o hL.1
    have hne : o.at ≠ p := fun e => hpn.1 (e ▸ at_mem o)
    have ht : st.hasType o.at [.fragment, .element, .text, .comment] = true := by
      rw [ht_of hx]; cases h : rx.kind.type <;> decide
    have hch : eraseN o.at r.children = pre ++ (av.map T.at ++ acc) := by
      rw [hc, erase_app _ _ _ fun h => (hpre _ h).1 (at_mem o)]; simp [eraseN]
    have hrm : ∀ m, st.remove o.at m = if m = o.at then some { rx with parent := none }
        else if m = p then some { r with children := pre ++ (av.map T.at ++ acc) } else st m := by
      intro m
      unfold Store.remove Store.detach
      rw [hx]
      cases rx with
      | mk a b c =>
        simp at hpar; subst hpar
        simp only [Store.upd]
        by_cases h1 : m = o.at
        · simp [h1, hne, hx]
        · by_cases h2 : m = p
          · subst h2; simp [h1, hp, hch]
          · simp [h1, h2]
    have hstay : ∀ y ∈ posL av, st.remove o.at y = st y := by
      intro y hy
      rw [hrm]
      have h1 : y ≠ o.at := fun e => hnd.2.2 _ (at_mem o) y hy e.symm
      have h2 : y ≠ p := fun e => hpn.2 (e ▸ hy)
      simp [h1, h2]
    obtain ⟨st', h1, h2, h3⟩ := remove_ref p len acc av (st.remove o.at) (pre := pre)
      (r := { r with children := pre ++ (av.map T.at ++ acc) }) (by rw [hrm]; simp [hne.symm]) rfl (laysL_frame cfg av p hL.2 hstay) hnd.2.1 hpn.2
      fun y hy => (hpre y hy).2
    refine ⟨st', by simpa [run, ht] using h1, h2, fun y hy hyn => ?_⟩
    rw [h3 y hy hyn.2, hrm]
    have : y ≠ o.at := fun e => hyn.1 (e ▸ at_mem o)
    simp [this, hy]

/-! ## Updates on the store -/

theorem compat_elem {k : List (KS V)} {u : Unit} {n : String} {as : List (String × V)} {cs : List (T V Unit)}
    {o : T V Nat} (h : compat cfg o (.elem k u n as cs) = true) :
    ∃ k0 x as0 cs0, o = .elem k0 x n as0 cs0 ∧ keyEq cfg k0 k = true := by
  cases o with
  | elem k0 x n0 as0 cs0 =>
    simp only [compat, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, rfl⟩ := h; exact ⟨_, _, _, _, rfl, h1⟩
  | _ => simp [compat] at h

theorem compat_text {k : List (KS V)} {u : Unit} {s : String} {o : T V Nat}
    (h : compat cfg o (.text k u s) = true) : ∃ k0 x s0, o = .text k0 x s0 ∧ keyEq cfg k0 k = true := by
  cases o with
  | text k0 x s0 =>
    simp only [compat, Bool.and_true] at h; exact ⟨_, _, _, rfl, h⟩
  | _ => simp [compat] at h

theorem compat_comment {k : List (KS V)} {u : Unit} {m : Bool} {d : String} {o : T V Nat}
    (h : compat cfg o (.comment k u m d) = true) :
    ∃ k0 x, o = .comment k0 x m d ∧ keyEq cfg k0 k = true := by
  cases o with
  | comment k0 x m0 d0 =>
    simp only [compat, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, rfl, rfl⟩ := h; exact ⟨_, _, rfl, h1⟩
  | _ => simp [compat] at h

/-- The children of the parent without the kept node. -/
def without (o : Option (T V Nat)) (ch : List Nat) : List Nat :=
  match o with
  | some o => eraseN o.at ch
  | none => ch

variable (hs : SameOK cfg)
include hs

mutual
/-- **The calls for one node on the store** (sec-custom-renderer-nodes): they are valid, leave the parent
    with the node as its last child, the node as the mounted tree says, and nothing else changed. -/
theorem updT_ref : ∀ (t : T V Unit) (p : Nat) (o : Option (T V Nat)) (len : Nat) (st : Store Nat V)
    (r : Rec Nat V), Wf t → (∀ u, o = some u → compat cfg u t = true) → st p = some r →
    (r.kind.type = .element ∨ r.kind.type = .fragment) → p < len → LaysL cfg st p (optL o) →
    (posL (optL o)).Nodup → (∀ y ∈ posL (optL o), y < len) → p ∉ posL (optL o) → Free st len →
    ∃ st', run (updT cfg p o t len).calls st len = some (st', (updT cfg p o t len).len) ∧
      st' p = some { r with children := without o r.children ++ [(updT cfg p o t len).lay.at] } ∧
      Lays cfg st' p (updT cfg p o t len).lay ∧
      (∀ y, y < len → y ≠ p → y ∉ posL (optL o) → st' y = st y) ∧ Free st' (updT cfg p o t len).len
  | .text k u s, p, o, len, st, r, _, hc, hp, hpk, hpl, hL, hnd, hlt, hpn, hf => by
    cases o with
    | some o =>
      obtain ⟨k0, x, s0, rfl, _⟩ := compat_text cfg (hc _ rfl)
      simp only [optL, posL, posT, List.append_nil, List.mem_singleton, LaysL, Lays, and_true] at hL hlt hpn
      have hxp : x ≠ p := fun e => hpn e.symm
      have hx' : x < len := hlt x rfl
      obtain ⟨st1, hr1, hx1, ho1⟩ : ∃ st1, run (if s0 = s then [] else [Call.setText x s]) st len = some (st1, len) ∧
          st1 x = some ⟨.text s, [], some p⟩ ∧ ∀ y, y ≠ x → st1 y = st y := by
        by_cases h : s0 = s
        · subst h; exact ⟨st, by simp [run], hL, fun _ _ => rfl⟩
        · refine ⟨st.setText x s, by simp [h, run, ht_of hL, Kind.type], ?_, fun y hy => ?_⟩
          · simp [Store.setText, Store.upd, hL, Kind.withText]
          · simp [Store.setText, Store.upd, hy]
      have hp1 : st1 p = some r := by rw [ho1 p hxp.symm]; exact hp
      obtain ⟨hok, hins⟩ := insert_ref st1 p x _ r hx1 (by simp [Kind.type]) hp1 hpk hxp _ (.inr ⟨rfl, rfl⟩)
      refine ⟨st1.insert p x none, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [updT]; rw [run_append, hr1]; simp [run, hok]
      · rw [hins]; simp [hxp.symm, updT, T.at, without]
      · simp only [updT, Lays]; rw [hins]; simp
      · intro y _ hyp hyx
        simp only [optL, posL, posT, List.append_nil, List.mem_singleton] at hyx
        rw [hins]; simp [hyx, hyp, ho1 y hyx]
      · intro y hy
        simp only [updT] at hy
        rw [hins]; simp [show y ≠ x by omega, show y ≠ p by omega, ho1 y (by omega), hf y hy]
    | none =>
      have hpne : len ≠ p := by omega
      have h1 : st.alloc len (.text s) len = some ⟨.text s, [], none⟩ := by simp [Store.alloc]
      have hp1 : st.alloc len (.text s) p = some r := by simp [Store.alloc, hpne.symm, hp]
      obtain ⟨hok, hins⟩ := insert_ref _ p len _ r h1 (by simp [Kind.type]) hp1 hpk hpne _ (.inl ⟨rfl, rfl⟩)
      refine ⟨(st.alloc len (.text s)).insert p len none, ?_, ?_, ?_, ?_, ?_⟩
      · simp [updT, run, NewKind.kind, hok]
      · rw [hins]; simp [hpne.symm, updT, T.at, without]
      · simp only [updT, Lays]; rw [hins]; simp
      · intro y hy hyp _; rw [hins]; simp [show y ≠ len by omega, hyp, Store.alloc]
      · intro y hy
        simp only [updT] at hy
        rw [hins]; simp [show y ≠ len by omega, show y ≠ p by omega, Store.alloc, hf y (by omega)]
  | .comment k u m d, p, o, len, st, r, _, hc, hp, hpk, hpl, hL, hnd, hlt, hpn, hf => by
    cases o with
    | some o =>
      obtain ⟨k0, x, rfl, _⟩ := compat_comment cfg (hc _ rfl)
      simp only [optL, posL, posT, List.append_nil, List.mem_singleton, LaysL, Lays, and_true] at hL hlt hpn
      have hxp : x ≠ p := fun e => hpn e.symm
      have hx' : x < len := hlt x rfl
      obtain ⟨hok, hins⟩ := insert_ref st p x _ r hL (by simp [Kind.type]) hp hpk hxp _ (.inr ⟨rfl, rfl⟩)
      refine ⟨st.insert p x none, ?_, ?_, ?_, ?_, ?_⟩
      · simp [updT, run, hok]
      · rw [hins]; simp [hxp.symm, updT, T.at, without]
      · simp only [updT, Lays]; rw [hins]; simp
      · intro y _ hyp hyx
        simp only [optL, posL, posT, List.append_nil, List.mem_singleton] at hyx
        rw [hins]; simp [hyx, hyp]
      · intro y hy
        simp only [updT] at hy
        rw [hins]; simp [show y ≠ x by omega, show y ≠ p by omega, hf y hy]
    | none =>
      have hpne : len ≠ p := by omega
      have h1 : st.alloc len (.comment d) len = some ⟨.comment d, [], none⟩ := by simp [Store.alloc]
      have hp1 : st.alloc len (.comment d) p = some r := by simp [Store.alloc, hpne.symm, hp]
      obtain ⟨hok, hins⟩ := insert_ref _ p len _ r h1 (by simp [Kind.type]) hp1 hpk hpne _ (.inl ⟨rfl, rfl⟩)
      refine ⟨(st.alloc len (.comment d)).insert p len none, ?_, ?_, ?_, ?_, ?_⟩
      · simp [updT, run, NewKind.kind, hok]
      · rw [hins]; simp [hpne.symm, updT, T.at, without]
      · simp only [updT, Lays]; rw [hins]; simp
      · intro y hy hyp _; rw [hins]; simp [show y ≠ len by omega, hyp, Store.alloc]
      · intro y hy
        simp only [updT] at hy
        rw [hins]; simp [show y ≠ len by omega, show y ≠ p by omega, Store.alloc, hf y (by omega)]
  | .elem k u n as cs, p, o, len, st, r, hw, hc, hp, hpk, hpl, hL, hnd, hlt, hpn, hf => by
    simp only [Wf] at hw
    cases o with
    | some o =>
      obtain ⟨k0, x, as0, cs0, rfl, _⟩ := compat_elem cfg (hc _ rfl)
      simp only [optL, posL, posT, List.append_nil, List.nodup_cons, List.mem_cons, not_or, LaysL, Lays,
        and_true] at hL hnd hlt hpn
      obtain ⟨⟨as1, hx, hat⟩, hLc⟩ := hL
      have hxp : x ≠ p := fun e => hpn.1 e.symm
      have hx' : x < len := hlt x (.inl rfl)
      obtain ⟨st1, hr1, hx1, ho1⟩ := ops_ref x len n (cs0.map T.at) (some p) (ops cfg as0 as) st as1 hx
      have hf1 : Free st1 len := fun y hy => by rw [ho1 y (by omega)]; exact hf y hy
      obtain ⟨st2, hr2, hx2, hL2, ho2, hf2⟩ := updL_ref cs x cs0 [] [] len st1 _ hw.2 hx1 (.inl rfl) hx'
        (by simp) (laysL_frame cfg cs0 x hLc fun y hy => ho1 y fun e => hnd.1 (e ▸ hy)) hnd.2
        (fun y hy => hlt y (.inr hy)) hnd.1 (by simp) hf1
      obtain ⟨hge, _, hpos⟩ := updL_pos cfg cs x cs0 len hnd.2 fun y hy => hlt y (.inr hy)
      simp only [List.nil_append] at hx2
      have hp2 : st2 p = some r := by rw [ho2 p hpl hxp.symm hpn.2, ho1 p hxp.symm]; exact hp
      obtain ⟨hok, hins⟩ := insert_ref st2 p x _ r hx2 (by simp [Kind.type]) hp2 hpk hxp _ (.inr ⟨rfl, rfl⟩)
      refine ⟨st2.insert p x none, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [updT]; rw [run_append, hr1]; simp only [Option.bind_some]
        rw [run_append, hr2]; simp [run, hok]
      · rw [hins]; simp [hxp.symm, updT, T.at, without]
      · simp only [updT, Lays]
        refine ⟨⟨_, by rw [hins, ite_eq_left rfl], attr_ops cfg hs as0 as hw.1 as1 hat⟩, ?_⟩
        refine laysL_frame cfg _ x hL2 fun y hy => ?_
        have h1 : y ≠ x := by
          rintro rfl; rcases hpos y hy with h | h
          · exact hnd.1 h
          · omega
        have h2 : y ≠ p := by
          rintro rfl; rcases hpos y hy with h | h
          · exact hpn.2 h
          · omega
        rw [hins]; simp [h1, h2]
      · intro y hy hyp hyx
        simp only [optL, posL, posT, List.append_nil, List.mem_cons, not_or] at hyx
        rw [hins]; simp [hyx.1, hyp, ho2 y hy hyx.1 hyx.2, ho1 y hyx.1]
      · intro y hy
        simp only [updT] at hy
        rw [hins]; simp [show y ≠ x by omega, show y ≠ p by omega, hf2 y hy]
    | none =>
      have hpne : len ≠ p := by omega
      have h1 : st.alloc len (.element n []) len = some ⟨.element n [], [], none⟩ := by simp [Store.alloc]
      obtain ⟨st1, hr1, hx1, ho1⟩ := ops_ref len (len + 1) n [] none (ops cfg [] as) _ [] h1
      have hf1 : Free st1 (len + 1) := fun y hy => by
        rw [ho1 y (by omega)]; simp [Store.alloc, show y ≠ len by omega, hf y (by omega)]
      obtain ⟨st2, hr2, hx2, hL2, ho2, hf2⟩ := updL_ref cs len [] [] [] (len + 1) st1 _ hw.2 hx1 (.inl rfl)
        (by omega) (by simp) (by simp [LaysL]) (by simp [posL]) (by simp [posL]) (by simp [posL]) (by simp) hf1
      obtain ⟨hge, _, hpos⟩ := updL_pos cfg cs len [] (len + 1) (by simp [posL]) (by simp [posL])
      simp only [List.nil_append] at hx2
      have hp2 : st2 p = some r := by
        rw [ho2 p (by omega) hpne.symm (by simp [posL]), ho1 p hpne.symm]; simp [Store.alloc, hpne.symm, hp]
      obtain ⟨hok, hins⟩ := insert_ref st2 p len _ r hx2 (by simp [Kind.type]) hp2 hpk hpne _ (.inl ⟨rfl, rfl⟩)
      refine ⟨st2.insert p len none, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [updT, run, NewKind.kind]; rw [run_append, hr1]; simp only [Option.bind_some]
        rw [run_append, hr2]; simp [run, hok]
      · rw [hins]; simp [hpne.symm, updT, T.at, without]
      · simp only [updT, Lays]
        refine ⟨⟨_, by rw [hins, ite_eq_left rfl], attr_ops cfg hs [] as hw.1 [] (fun j => by simp [getAttr, want, oget])⟩, ?_⟩
        refine laysL_frame cfg _ len hL2 fun y hy => ?_
        have : len + 1 ≤ y := by rcases hpos y hy with h | h; · simp [posL] at h
                                 · omega
        rw [hins]; simp [show y ≠ len by omega, show y ≠ p by omega]
      · intro y hy hyp _
        rw [hins]; simp [show y ≠ len by omega, hyp, ho2 y (by omega) (by omega) (by simp [posL]),
          ho1 y (by omega), Store.alloc]
      · intro y hy
        simp only [updT] at hy
        rw [hins]; simp [show y ≠ len by omega, show y ≠ p by omega, hf2 y hy]
/-- **The calls for the children of a node on the store** (sec-custom-renderer-nodes): they are valid and
    leave, after the children `pre` that are not theirs and the children `acc` that were placed before,
    the new trees in order; the mounted trees that were not kept are no longer children; no other
    node changes. -/
theorem updL_ref : ∀ (ts : List (T V Unit)) (p : Nat) (av : List (T V Nat)) (pre acc : List Nat) (len : Nat)
    (st : Store Nat V) (r : Rec Nat V), WfL ts → st p = some r →
    (r.kind.type = .element ∨ r.kind.type = .fragment) → p < len →
    r.children = pre ++ (av.map T.at ++ acc) → LaysL cfg st p av → (posL av).Nodup →
    (∀ y ∈ posL av, y < len) → p ∉ posL av → (∀ y ∈ pre, y ∉ posL av) → Free st len →
    ∃ st', run (updL cfg p av ts len).calls st len = some (st', (updL cfg p av ts len).len) ∧
      st' p = some { r with children := pre ++ (acc ++ (updL cfg p av ts len).lay.map T.at) } ∧
      LaysL cfg st' p (updL cfg p av ts len).lay ∧
      (∀ y, y < len → y ≠ p → y ∉ posL av → st' y = st y) ∧ Free st' (updL cfg p av ts len).len
  | [], p, av, pre, acc, len, st, r, _, hp, _, hpl, hch, hL, hnd, hlt, hpn, hpre, hf => by
    obtain ⟨st', h1, h2, h3⟩ := remove_ref cfg p len acc av st r pre hp hch hL hnd hpn hpre
    refine ⟨st', by simpa [updL] using h1, by simpa [updL] using h2, by simp [updL, LaysL],
      fun y _ hy hyn => h3 y hy hyn, fun y hy => ?_⟩
    simp only [updL] at hy
    rw [h3 y (by omega) fun h => by have := hlt y h; omega]; exact hf y hy
  | t :: ts, p, av, pre, acc, len, st, r, hw, hp, hpk, hpl, hch, hL, hnd, hlt, hpn, hpre, hf => by
    simp only [WfL] at hw
    have hperm := pick_perm cfg t av
    have hm := fun y => hperm.mem_iff (a := y)
    have hnd' := hperm.nodup_iff.mp hnd
    rw [List.nodup_append] at hnd'
    have hoL : LaysL cfg st p (optL (pick cfg t av).1) ∧ LaysL cfg st p (pick cfg t av).2 := by
      rcases pick_spec cfg t av with ⟨h1, h2, _⟩ | ⟨a, o, b, h1, h2, _, _⟩
      · rw [h1, h2]; exact ⟨by simp [optL, LaysL], hL⟩
      · rw [h2]; rw [h1, laysL_append] at hL; simp only [LaysL] at hL
        exact ⟨by simp [optL, LaysL, hL.2.1], (laysL_append cfg a b).mpr ⟨hL.1, hL.2.2⟩⟩
    have hcp : ∀ u, (pick cfg t av).1 = some u → compat cfg u t = true := by
      intro u hu
      rcases pick_spec cfg t av with ⟨h1, _, _⟩ | ⟨a, o, b, _, h2, h3, _⟩
      · rw [h1] at hu; cases hu
      · rw [h2] at hu; cases hu; exact h3
    have hwo : without (pick cfg t av).1 r.children = pre ++ ((pick cfg t av).2.map T.at ++ acc) := by
      rcases pick_spec cfg t av with ⟨h1, h2, _⟩ | ⟨a, o, b, h1, h2, _, _⟩
      · rw [h1, h2]; exact hch
      · rw [h2, hch]
        have hpre' : o.at ∉ pre := fun h => hpre _ h (map_at_sub av _ (by rw [h1]; simp))
        have ha' : o.at ∉ a.map T.at := by
          intro h
          rw [h1, posL_append, List.nodup_append] at hnd
          exact hnd.2.2 _ (map_at_sub a _ h) _ (by simp only [posL, List.mem_append]; exact .inl (at_mem o)) rfl
        simp only [without, h1, List.map_append, List.map_cons, List.append_assoc]
        rw [erase_app _ _ _ hpre', erase_app _ _ _ ha']; simp [eraseN]
    obtain ⟨st1, hr1, hp1, hL1, ho1, hf1⟩ := updT_ref t p (pick cfg t av).1 len st r hw.1 hcp hp hpk hpl hoL.1
      hnd'.1 (fun y hy => hlt y ((hm y).mpr (List.mem_append_left _ hy)))
      (fun h => hpn ((hm p).mpr (List.mem_append_left _ h))) hf
    obtain ⟨hge, _, hpos⟩ := updT_pos cfg t p (pick cfg t av).1 len hnd'.1
      fun y hy => hlt y ((hm y).mpr (List.mem_append_left _ hy))
    have hlt2 : ∀ y ∈ posL (pick cfg t av).2, y < len := fun y hy =>
      hlt y ((hm y).mpr (List.mem_append_right _ hy))
    have hpn2 : p ∉ posL (pick cfg t av).2 := fun h => hpn ((hm p).mpr (List.mem_append_right _ h))
    obtain ⟨st2, hr2, hp2, hL2, ho2, hf2⟩ := updL_ref ts p (pick cfg t av).2 pre
      (acc ++ [(updT cfg p (pick cfg t av).1 t len).lay.at]) (updT cfg p (pick cfg t av).1 t len).len st1 _
      hw.2 hp1 hpk (by omega) (by simp [hwo])
      (laysL_frame cfg _ p hoL.2 fun y hy => ho1 y (hlt2 y hy) (fun e => hpn2 (e ▸ hy))
        fun h => hnd'.2.2 y h y hy rfl)
      hnd'.2.1 (fun y hy => Nat.lt_of_lt_of_le (hlt2 y hy) hge) hpn2
      (fun y hy h => hpre y hy ((hm y).mpr (List.mem_append_right _ h))) hf1
    refine ⟨st2, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [updL]; rw [run_append, hr1]; exact hr2
    · rw [hp2]; simp [updL]
    · simp only [updL, LaysL]
      refine ⟨lays_frame cfg _ p hL1 fun y hy => ?_, hL2⟩
      have h1 : y ∉ posL (pick cfg t av).2 := by
        intro h
        rcases hpos y hy with h' | h'
        · exact hnd'.2.2 y h' y h rfl
        · have := hlt2 y h; omega
      have h2 : y ≠ p := by
        rintro rfl
        rcases hpos y hy with h' | h'
        · exact hpn ((hm y).mpr (List.mem_append_left _ h'))
        · omega
      refine ho2 y ?_ h2 h1
      rcases hpos y hy with h' | h'
      · exact Nat.lt_of_lt_of_le (hlt y ((hm y).mpr (List.mem_append_left _ h'))) hge
      · exact h'.2
    · intro y hy hyp hyn
      have hyn' := fun h => hyn ((hm y).mpr h)
      simp only [List.mem_append, imp_false, not_or] at hyn'
      rw [ho2 y (by omega) hyp hyn'.2, ho1 y hy hyp hyn'.1]
    · simpa [updL] using hf2
end

end SvelteElements.Pkg22CustomRenderers03
