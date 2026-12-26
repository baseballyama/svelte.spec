/-
  Annex D.6 (SvelteRender), work package 02-markup-09: which parts of an element an attribute can change
  (`slots`, `apply_frame`), and the two induction principles over the reachable states (`Reach`) from which
  the theorems of `Pkg02Markup09Thm.lean` follow: a property that every application and every edit keeps
  holds always (`always`); a property that the application of an attribute establishes, and that nothing else
  changes, holds for the current value of the attribute after its creation and after every update (`current`).
-/
import SvelteRender.Pkg02Markup09
import SvelteRender.Identity

namespace SvelteRender.Pkg02Markup09

open SvelteCore

variable {V : Type}

/-! ## Association lists -/

section
variable {α β : Type} [DecidableEq α]

theorem look_append (l : List (α × β)) (k : α) (p : α × β) :
    look (l ++ [p]) k = (look l k).or (if k = p.1 then some p.2 else none) := by
  unfold look
  induction l with
  | nil =>
    by_cases h : k = p.1
    · simp [List.lookup, h]
    · have : (k == p.1) = false := by simp [h]
      simp [List.lookup, h, this]
  | cons q l ih =>
    simp only [List.cons_append, List.lookup]
    by_cases h : k = q.1
    · simp [h]
    · have : (k == q.1) = false := by simp [h]
      simp only [this]; exact ih

theorem look_del (l : List (α × β)) (k k' : α) : look (del l k) k' = if k' = k then none else look l k' := by
  unfold del look
  induction l with
  | nil => simp
  | cons q l ih =>
    by_cases hq : q.1 = k
    · subst hq
      simp only [List.filter, beq_self_eq_true, Bool.not_true]
      rw [ih]
      by_cases hk : k' = q.1
      · simp [hk]
      · have e : (k' == q.1) = false := by simp [hk]
        simp [hk, List.lookup, e]
    · have e : (!q.1 == k) = true := by simp [hq]
      simp only [List.filter, e, List.lookup]
      by_cases hk : k' = q.1
      · subst hk; simp [hq]
      · have e : (k' == q.1) = false := by simp [hk]
        simp only [e]; exact ih

theorem look_put (l : List (α × β)) (k k' : α) (v : β) :
    look (put l k v) k' = if k' = k then some v else look l k' := by
  unfold put
  rw [look_append, look_del]
  by_cases hk : k' = k <;> simp [hk]

end

@[simp] theorem setA_attr (d : Dom V) (x n s k) :
    look (d.setA x n s).attrs k = if k = (x, n) then some s else look d.attrs k := look_put _ _ _ _
@[simp] theorem delA_attr (d : Dom V) (n k) :
    look (d.delA n).attrs k = if k = (false, n) then none else look d.attrs k := look_del _ _ _
@[simp] theorem setA_value (d : Dom V) (x n s) : (d.setA x n s).value = d.value := rfl
@[simp] theorem setA_checked (d : Dom V) (x n s) : (d.setA x n s).checked = d.checked := rfl
@[simp] theorem setA_text (d : Dom V) (x n s) : (d.setA x n s).text = d.text := rfl
@[simp] theorem setA_props (d : Dom V) (x n s) : (d.setA x n s).props = d.props := rfl
@[simp] theorem setA_queued (d : Dom V) (x n s) : (d.setA x n s).queued = d.queued := rfl
@[simp] theorem delX_attr (d : Dom V) (n k) :
    look (d.delX n).attrs k = if k = (true, n) then none else look d.attrs k := look_del _ _ _
@[simp] theorem delA_value (d : Dom V) (n) : (d.delA n).value = d.value := rfl
@[simp] theorem delA_checked (d : Dom V) (n) : (d.delA n).checked = d.checked := rfl
@[simp] theorem delA_text (d : Dom V) (n) : (d.delA n).text = d.text := rfl
@[simp] theorem delA_props (d : Dom V) (n) : (d.delA n).props = d.props := rfl
@[simp] theorem delA_queued (d : Dom V) (n) : (d.delA n).queued = d.queued := rfl

/-! ## The parts that an attribute can change -/

/-- The parts that the assignment of a property changes. -/
def propSlots (I : Idl) (T : Tag) (p : String) : List Slot :=
  match I.kind T.ns T.name p with
  | .none | .own => [.prop p]
  | .bool a | .str a | .num a | .flag a _ _ => [.attr (false, a)]
  | .value => if T.own I then [.value] else [.attr (false, "value")]
  | .checked => [.checked]
  | .defaultValue => if T.name == "textarea" then [.text] else [.attr (false, "value")]
  | .defaultChecked => [.attr (false, "checked")]

/-- The parts that a step of ApplyAttribute can change (sec-applyattribute). -/
def slots (I : Idl) (T : Tag) : Route → List Slot
  | .template | .other | .event | .custom | .select => []
  | .autofocus => .queue :: propSlots I T "autofocus"
  | .muted => propSlots I T "muted"
  | .value => propSlots I T "value"
  | .checked => propSlots I T "checked"
  | .selected => [.attr (false, "selected")]
  | .keepValue => propSlots I T "defaultValue" ++
      if I.kind T.ns T.name "value" = .value then propSlots I T "value" else []
  | .keepChecked => .checked :: propSlots I T "defaultChecked"
  | .prop p => propSlots I T p
  | .xlink n => [.attr (true, n)]
  | .plain n => .attr (false, n) :: (if hasSetter I T n then propSlots I T n else [])

/-- Two elements agree on a part. -/
def Same (s : Slot) (d d' : Dom V) : Prop := match s with
  | .attr k => look d'.attrs k = look d.attrs k
  | .prop p => look d'.props p = look d.props p
  | .value => d'.value = d.value
  | .checked => d'.checked = d.checked
  | .text => d'.text = d.text
  | .queue => d'.queued = d.queued

theorem Same.refl (s : Slot) (d : Dom V) : Same s d d := by cases s <;> rfl
theorem Same.trans {s : Slot} {a b c : Dom V} (h1 : Same s a b) (h2 : Same s b c) : Same s a c := by
  cases s <;> exact Eq.trans h2 h1

theorem same_setA {s : Slot} (d : Dom V) {x n t} (h : s ≠ .attr (x, n)) : Same s d (d.setA x n t) := by
  cases s <;> simp only [Same, setA_value, setA_checked, setA_text, setA_props, setA_queued]
  rename_i k
  have : k ≠ (x, n) := fun e => h (by rw [e])
  simp [this]

theorem same_delA {s : Slot} (d : Dom V) {n} (h : s ≠ .attr (false, n)) : Same s d (d.delA n) := by
  cases s <;> simp only [Same, delA_value, delA_checked, delA_text, delA_props, delA_queued]
  rename_i k
  have : k ≠ (false, n) := fun e => h (by rw [e])
  simp [this]

theorem same_delX {s : Slot} (d : Dom V) {n} (h : s ≠ .attr (true, n)) : Same s d (d.delX n) := by
  cases s <;> simp only [Same, Dom.delX]
  rename_i k
  have : k ≠ (true, n) := fun e => h (by rw [e])
  rw [look_del, ite_eq_right this]

theorem ok_eq {α : Type} {a b : α} (h : (pure a : R V α) = .ok b) : a = b := E.pure_ok h

variable {C : ACtx V} {I : Idl} {T : Tag}

/-- The assignment of a property changes only its parts. -/
theorem setProp_frame {p : String} {v : V} {d d' : Dom V} (h : setProp C I T p v d = .ok d') {s : Slot}
    (hs : s ∉ propSlots I T p) : Same s d d' := by
  unfold setProp at h
  unfold propSlots at hs
  split at h <;> rename_i hk <;> simp only [hk, List.mem_singleton] at hs
  · cases ok_eq h
    cases s <;> simp only [Same]
    rename_i q
    rw [look_put, ite_eq_right (fun e => hs (by rw [e]))]
  · cases ok_eq h
    cases s <;> simp only [Same]
    rename_i q
    rw [look_put, ite_eq_right (fun e => hs (by rw [e]))]
  · cases ok_eq h
    split
    · exact same_setA d hs
    · exact same_delA d hs
  · obtain ⟨t, -, h⟩ := E.bind_ok h; cases ok_eq h; exact same_setA d hs
  · obtain ⟨t, -, h⟩ := E.bind_ok h; cases ok_eq h; exact same_setA d hs
  · cases ok_eq h; exact same_setA d hs
  · obtain ⟨t, -, h⟩ := E.bind_ok h
    cases ok_eq h
    split
    · rename_i ho; simp only [ho, ↓reduceIte, List.mem_singleton] at hs
      cases s <;> first | rfl | exact absurd rfl hs
    · rename_i ho; simp only [ho, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs; exact same_setA d hs
  · cases ok_eq h; cases s <;> first | rfl | exact absurd rfl hs
  · obtain ⟨t, -, h⟩ := E.bind_ok h
    cases ok_eq h
    split
    · rename_i ho; simp only [ho, ↓reduceIte, List.mem_singleton] at hs
      cases s <;> first | rfl | exact absurd rfl hs
    · rename_i ho; simp only [ho, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs; exact same_setA d hs
  · cases ok_eq h
    split
    · exact same_setA d hs
    · exact same_delA d hs

/-- **A step of ApplyAttribute changes only its parts** (sec-applyattribute). -/
theorem apply_frame {r : Route} {v : V} {d d' : Dom V} (h : apply C I T r v d = .ok d') {s : Slot}
    (hs : s ∉ slots I T r) : Same s d d' := by
  unfold apply at h
  unfold slots at hs
  split at h <;> dsimp only at hs
  case h_6 =>
    simp only [List.mem_cons, not_or] at hs
    split at h
    · obtain ⟨e, he, h⟩ := E.bind_ok h
      cases ok_eq h
      refine (setProp_frame he hs.2).trans ?_
      cases s <;> first | rfl | exact absurd rfl hs.1
    · cases ok_eq h; exact .refl _ _
  case h_7 => exact setProp_frame h hs
  case h_8 => exact setProp_frame h hs
  case h_9 => exact setProp_frame h hs
  case h_10 =>
    simp only [List.mem_singleton] at hs
    cases ok_eq h
    split
    · split
      · exact .refl _ _
      · exact same_setA d hs
    · exact same_delA d hs
  case h_11 =>
    simp only [List.mem_append, not_or] at hs
    obtain ⟨e, he, h⟩ := E.bind_ok h
    refine (setProp_frame he hs.1).trans ?_
    split at h
    · rename_i hk
      have h2 := hs.2
      simp only [hk, ↓reduceIte, propSlots] at h2
      cases ok_eq h
      split
      · rename_i ho; simp only [ho, ↓reduceIte, List.mem_singleton] at h2
        cases s <;> first | rfl | exact absurd rfl h2
      · rename_i ho; simp only [ho, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h2
        exact same_setA e h2
    · cases ok_eq h; exact .refl _ _
  case h_12 =>
    simp only [List.mem_cons, not_or] at hs
    obtain ⟨e, he, h⟩ := E.bind_ok h
    refine (setProp_frame he hs.2).trans ?_
    cases ok_eq h
    split
    · cases s <;> first | rfl | exact absurd rfl hs.1
    · exact .refl _ _
  case h_13 => exact setProp_frame h hs
  case h_14 =>
    simp only [List.mem_singleton] at hs
    split at h
    · cases ok_eq h; exact same_delX d hs
    · obtain ⟨t, -, h⟩ := E.bind_ok h; cases ok_eq h; exact same_setA d hs
  case h_15 =>
    simp only [List.mem_cons, not_or] at hs
    split at h
    · cases ok_eq h; exact same_delA d hs.1
    · split at h
      · rename_i hx
        simp only [Bool.and_eq_true] at hx
        have h2 := hs.2
        rw [ite_eq_left hx.2] at h2
        exact setProp_frame h h2
      · obtain ⟨t, -, h⟩ := E.bind_ok h; cases ok_eq h; exact same_setA d hs.1
  all_goals (cases ok_eq h; exact .refl _ _)

theorem edit_frame (x : Edit V) (d : Dom V) {s : Slot} (h : s ≠ x.slot) : Same s d (edit x d) := by
  cases x with
  | value t => cases s <;> first | rfl | exact absurd rfl h
  | checked t => cases s <;> first | rfl | exact absurd rfl h
  | prop p v =>
    cases s <;> simp only [Same, edit]
    rename_i q
    rw [look_put, ite_eq_right (fun e => h (by rw [e]; rfl))]
  | attr k t =>
    cases t with
    | none =>
      cases s <;> simp only [Same, edit]
      rename_i q
      rw [look_del, ite_eq_right (fun e => h (by rw [e]; rfl))]
    | some t =>
      cases s <;> simp only [Same, edit]
      rename_i q
      rw [look_put, ite_eq_right (fun e => h (by rw [e]; rfl))]

/-! ## Runs of `steps` -/

variable {sc : Scope V}

theorem steps_cons {i : Item} {is : List Item} {olds vs : List V} {d d' : Dom V}
    (h : steps C I T sc (i :: is) olds d = .ok (vs, d')) :
    ∃ v e vs', attrValue C.toRCtx sc i.2 = .ok v ∧
      ((kept C (route T i) olds.head? v = true ∧ e = d) ∨
        (kept C (route T i) olds.head? v = false ∧ apply C I T (route T i) v d = .ok e)) ∧
      steps C I T sc is olds.tail e = .ok (vs', d') ∧ vs = v :: vs' := by
  simp only [steps] at h
  obtain ⟨v, hv, h⟩ := E.bind_ok h
  obtain ⟨e, he, h⟩ := E.bind_ok h
  obtain ⟨⟨vs', d2⟩, hr, h⟩ := E.bind_ok h
  cases ok_eq h
  refine ⟨v, e, vs', hv, ?_, hr, rfl⟩
  unfold step at he
  split at he
  · exact .inl ⟨by assumption, (ok_eq he).symm⟩
  · rename_i hu; exact .inr ⟨by simpa using hu, he⟩

/-- A property that the application of each attribute keeps. -/
def Keeps (C : ACtx V) (I : Idl) (T : Tag) (P : Dom V → Prop) (is : List Item) : Prop :=
  ∀ i ∈ is, ∀ v d d', apply C I T (route T i) v d = .ok d' → P d → P d'

theorem steps_keep {P : Dom V → Prop} : ∀ {is : List Item} {olds vs : List V} {d d' : Dom V},
    Keeps C I T P is → steps C I T sc is olds d = .ok (vs, d') → P d → P d'
  | [], _, _, _, _, _, h, hp => by cases ok_eq h; exact hp
  | i :: is, olds, vs, d, d', hk, h, hp => by
    obtain ⟨v, e, vs', -, h1, h2, -⟩ := steps_cons h
    refine steps_keep (fun j hj => hk j (List.mem_cons_of_mem _ hj)) h2 ?_
    rcases h1 with ⟨-, rfl⟩ | ⟨-, h1⟩
    · exact hp
    · exact hk i (List.mem_cons_self ..) v d e h1 hp

theorem steps_length : ∀ {is : List Item} {olds vs : List V} {d d' : Dom V},
    steps C I T sc is olds d = .ok (vs, d') → vs.length = is.length
  | [], _, _, _, _, h => by cases ok_eq h; rfl
  | i :: is, olds, vs, d, d', h => by
    obtain ⟨v, e, vs', -, -, h2, rfl⟩ := steps_cons h
    simp [steps_length h2]

/-- The attribute `i` in a run: `Q` holds afterwards for its value if its application establishes `Q`, the
    others keep it, and it held before for the previous value. When there is no previous value, a nullish `value`
    is not applied; then `Q` must follow from a property `P` that held before and that the others keep. -/
theorem steps_at (HL : Laws C) {Q : V → Dom V → Prop} {P : Dom V → Prop} {i : Item} {post : List Item}
    (est : ∀ v d d', apply C I T (route T i) v d = .ok d' → Q v d')
    (sk : ∀ v d, route T i = .value → C.nullish v = true → P d → Q v d) :
    ∀ {pre : List Item} {olds vs : List V} {d d' : Dom V},
      (∀ v, Keeps C I T (Q v) (pre ++ post)) → Keeps C I T P (pre ++ post) →
      (olds[pre.length]? = none → P d) →
      steps C I T sc (pre ++ i :: post) olds d = .ok (vs, d') →
      (∀ o, olds[pre.length]? = some o → Q o d) →
      ∃ v, vs[pre.length]? = some v ∧ attrValue C.toRCtx sc i.2 = .ok v ∧ Q v d'
  | [], olds, vs, d, d', hk, _, hp, h, hq => by
    obtain ⟨v, e, vs', hv, h1, h2, rfl⟩ := steps_cons h
    refine ⟨v, rfl, hv, steps_keep (hk v) h2 ?_⟩
    rcases h1 with ⟨hu, rfl⟩ | ⟨-, h1⟩
    · cases olds with
      | nil =>
        simp only [kept, unchanged, List.head?_nil, Option.isNone_none, Bool.true_and, Bool.false_or,
          Bool.and_eq_true, decide_eq_true_eq] at hu
        exact sk v _ hu.1 hu.2 (hp rfl)
      | cons o olds =>
        simp only [kept, unchanged, List.head?_cons, Option.isNone_some, Bool.false_and, Bool.or_false] at hu
        cases HL.same_eq _ _ hu
        exact hq _ rfl
    · exact est v d e h1
  | j :: pre, olds, vs, d, d', hk, hkp, hp, h, hq => by
    obtain ⟨v, e, vs', -, h1, h2, rfl⟩ := steps_cons h
    have := steps_at HL est sk (pre := pre) (olds := olds.tail)
      (fun v k hk' => hk v k (List.mem_cons_of_mem _ hk')) (fun k hk' => hkp k (List.mem_cons_of_mem _ hk'))
      (fun hn => ?_) h2 (fun o ho => ?_)
    · simpa using this
    · have hd : P d := hp (by
        cases olds with
        | nil => rfl
        | cons o olds => simpa using hn)
      rcases h1 with ⟨-, rfl⟩ | ⟨-, h1⟩
      · exact hd
      · exact hkp j (List.mem_cons_self ..) v d e h1 hd
    · have ho : Q o d := by
        cases olds with
        | nil => simp at ho
        | cons a olds => exact hq o (by simpa using ho)
      rcases h1 with ⟨-, rfl⟩ | ⟨-, h1⟩
      · exact ho
      · exact hk o j (List.mem_cons_self ..) v d e h1 ho

/-! ## The two induction principles -/

variable {items : List Item} {text : String} {S : List Slot} {L : Live V}

theorem create_eq (h : create C I T items text sc = .ok L) :
    steps C I T sc (dyn T items) [] (template I T items text) = .ok (L.vals, L.dom) := by
  unfold create at h
  obtain ⟨⟨vs, d⟩, h1, h⟩ := E.bind_ok h
  cases ok_eq h; exact h1

theorem update_eq {L' : Live V} (h : update C I T items sc L = .ok L') :
    steps C I T sc (dyn T items) L.vals L.dom = .ok (L'.vals, L'.dom) := by
  unfold update at h
  obtain ⟨⟨vs, d⟩, h1, h⟩ := E.bind_ok h
  cases ok_eq h; exact h1

/-- **A property of the element of the template that no attribute and no edit changes holds always.** -/
theorem always {P : Dom V → Prop} (h0 : P (template I T items text)) (hk : Keeps C I T P (dyn T items))
    (he : ∀ x : Edit V, x.slot ∉ S → ∀ d, P d → P (edit x d)) (h : Reach C I T items text S sc L) : P L.dom := by
  induction h with
  | create h => exact steps_keep hk (create_eq h) h0
  | update _ h ih => exact steps_keep hk (update_eq h) ih
  | edit x _ hx ih => exact he x hx _ ih

/-- `i` is an attribute of the element that `create` and `update` apply, and the only one of these that can
    change a part in `S`. -/
def Alone (I : Idl) (T : Tag) (items : List Item) (i : Item) (S : List Slot) : Prop :=
  (route T i).dynamic = true ∧ ∃ pre post, items = pre ++ i :: post ∧
    ∀ j ∈ pre ++ post, (route T j).dynamic = true → ∀ s ∈ S, s ∉ slots I T (route T j)

theorem Alone.mono {i : Item} {S S' : List Slot} (h : Alone I T items i S) (hs : ∀ s ∈ S', s ∈ S) :
    Alone I T items i S' :=
  ⟨h.1, h.2.imp fun _ h => h.imp fun _ h => ⟨h.1, fun j hj hd s h' => h.2 j hj hd s (hs s h')⟩⟩

theorem Reach.mono {S S' : List Slot} (h : Reach C I T items text S sc L) (hs : ∀ s ∈ S', s ∈ S) :
    Reach C I T items text S' sc L := by
  induction h with
  | create h => exact .create h
  | update _ h ih => exact .update ih h
  | edit x _ hx ih => exact .edit x ih fun h' => hx (hs _ h')

/-- `Q` depends only on the parts in `S`. -/
def Local (S : List Slot) (P : Dom V → Prop) : Prop := ∀ d d', (∀ s ∈ S, Same s d d') → P d → P d'

theorem dyn_split {pre post : List Item} {i : Item} (hi : (route T i).dynamic = true) :
    dyn T (pre ++ i :: post) = dyn T pre ++ i :: dyn T post := by simp [dyn, hi]

theorem keeps_local {P : Dom V → Prop} {pre post : List Item} (hl : Local S P)
    (hs : ∀ j ∈ pre ++ post, (route T j).dynamic = true → ∀ s ∈ S, s ∉ slots I T (route T j)) :
    Keeps C I T P (dyn T pre ++ dyn T post) := by
  intro j hj w d d' h1 hq
  have hj : j ∈ pre ++ post ∧ (route T j).dynamic = true := by
    simp only [dyn, ← List.filter_append, List.mem_filter] at hj; exact hj
  exact hl d d' (fun s hs' => apply_frame h1 (hs j hj.1 hj.2 s hs')) hq

/-- `current` with the previous values, and for a `value` attribute: `P` is a property of the element of the
    template from which `Q` follows for a nullish first value, which is not applied. -/
theorem current_at (HL : Laws C) {Q : V → Dom V → Prop} {P : Dom V → Prop} {i : Item} {pre post : List Item}
    (hi : (route T i).dynamic = true)
    (hs : ∀ j ∈ pre ++ post, (route T j).dynamic = true → ∀ s ∈ S, s ∉ slots I T (route T j))
    (est : ∀ v d d', apply C I T (route T i) v d = .ok d' → Q v d')
    (sk : ∀ v d, route T i = .value → C.nullish v = true → P d → Q v d) (hl : ∀ v, Local S (Q v))
    (hp : Local S P) (h0 : P (template I T (pre ++ i :: post) text))
    (h : Reach C I T (pre ++ i :: post) text S sc L) :
    ∃ v, L.vals[(dyn T pre).length]? = some v ∧ attrValue C.toRCtx sc i.2 = .ok v ∧ Q v L.dom := by
  have hk : ∀ v, Keeps C I T (Q v) (dyn T pre ++ dyn T post) := fun v => keeps_local (hl v) hs
  have hkp : Keeps C I T P (dyn T pre ++ dyn T post) := keeps_local hp hs
  induction h with
  | create h =>
    have h := create_eq h
    rw [dyn_split hi] at h
    exact steps_at HL est sk hk hkp (fun _ => h0) h (by simp)
  | update _ h ih =>
    have h := update_eq h
    rw [dyn_split hi] at h
    obtain ⟨v, h1, -, h3⟩ := ih
    exact steps_at HL est sk hk hkp (fun hn => by rw [h1] at hn; cases hn) h
      (fun o ho => by rw [h1] at ho; cases ho; exact h3)
  | edit x _ hx ih =>
    obtain ⟨v, h1, h2, h3⟩ := ih
    exact ⟨v, h1, h2, hl v _ _ (fun s hs' => edit_frame x _ (fun e => hx (e ▸ hs'))) h3⟩

/-- **After the creation of the element, after every update, and as long as nobody else changes the parts in
    `S`, `Q` holds for the current value of the attribute `i`**: if the application of a value establishes `Q`
    for it, `Q` depends only on the parts in `S`, and no other attribute can change these
    (attr.runtime.update). For every attribute that is always applied; for `value` see `current_at`. -/
theorem current (HL : Laws C) {Q : V → Dom V → Prop} {i : Item} (ha : Alone I T items i S)
    (hv : route T i ≠ .value) (est : ∀ v d d', apply C I T (route T i) v d = .ok d' → Q v d')
    (hl : ∀ v, Local S (Q v)) (h : Reach C I T items text S sc L) : ∃ v, attrValue C.toRCtx sc i.2 = .ok v ∧ Q v L.dom := by
  obtain ⟨hi, pre, post, rfl, hs⟩ := ha
  obtain ⟨v, -, h⟩ := current_at HL (P := fun _ => True) hi hs est (fun _ _ h => absurd h hv) hl
    (fun _ _ _ h => h) trivial h
  exact ⟨v, h⟩

end SvelteRender.Pkg02Markup09
