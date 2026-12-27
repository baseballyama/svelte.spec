/-
  Annex D.7 (SvelteSSR), work package 00-front-15: `Spec` leaves no case out (conformance.profile.ssr,
  sec-ssr-construct-output).

  `Spec` gives results by rules, so a construct or a case without a rule would have no output, and the theorems on its results
  would say nothing about it. `render_outcome` excludes this: for a host whose operations end with a value or an exception
  (`Host.Total`) and that names only the snippets and components of the program, `Spec` gives a component a result, unless its
  rendering does not end, that is, the renderer meets every bound on nested steps. In particular no start tag, no element and
  no block is a case that the model refuses.
-/
import SvelteSSR.Pkg00Front15Profile

namespace SvelteSSR.Pkg00Front15

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg11Bindings04 (BItem BExpr BCtx Start Entry Sel startTag itemStep bindStep spreadStep bindVal textContent
  includes staticText valueAttr isSpread mkEntry entryOut liftR callFn)
open SvelteRender.BindEventsExt (serverNo)

set_option autoImplicit false

variable {V σ α β : Type}

/-! ## Results that are not errors of the model -/

/-- A value or a JavaScript exception. -/
def Fine (x : Except (Err V) α) : Prop := ∀ s, x ≠ .error (.model s)

theorem fine_ok (a : α) : Fine (V := V) (.ok a) := fun _ h => by cases h

theorem fine_pure (a : α) : Fine (V := V) (pure a) := fine_ok a

theorem fine_bind {x : R V α} {f : α → R V β} (h : Fine x) (k : ∀ a, x = .ok a → Fine (f a)) : Fine (x >>= f) := by
  cases x with
  | ok a => exact k a rfl
  | error e =>
    cases e with
    | js v => intro s hs; cases hs
    | model s => exact absurd rfl (h s)

/-- A computation that ends with a value or an exception from every state. -/
def Ran (x : Mo σ V α) : Prop := ∀ s, Fine (x s).1

theorem ran_pure (a : α) : Ran (V := V) (σ := σ) (pure a) := fun _ => fine_ok a

theorem ran_bind {x : Mo σ V α} {f : α → Mo σ V β} (h : Ran x) (k : ∀ a, (∃ s s', x s = (.ok a, s')) → Ran (f a)) :
    Ran (x >>= f) := by
  intro s
  show Fine (match x s with | (.ok a, s') => f a s' | (.error e, s') => (.error e, s')).1
  have hx := h s
  cases e : x s with
  | mk r s' =>
    rw [e] at hx
    cases r with
    | ok a => exact k a ⟨s, s', e⟩ s'
    | error e => exact fun t ht => hx t (by cases ht; rfl)

/-- A computation that ends with a value is a first one that does, and what follows it. -/
theorem mo_ok {x : Mo σ V α} {f : α → Mo σ V β} {s s' : σ} {b : β} (h : (x >>= f) s = (.ok b, s')) :
    ∃ a s1, x s = (.ok a, s1) ∧ f a s1 = (.ok b, s') := by
  change (match x s with | (.ok a, s') => f a s' | (.error e, s') => (.error e, s')) = _ at h
  split at h
  · rename_i a s1 e; exact ⟨a, s1, e, h⟩
  · cases h

theorem ran_lift {r : R V α} (h : Fine r) : Ran (lift (σ := σ) r) := fun _ => h

theorem ran_throw (v : V) : Ran (throwV (σ := σ) (α := α) v) := fun _ _ h => by cases h

/-- The same for the computations of `Pkg11Bindings04`. -/
def RanM (x : Pkg11Bindings04.M V α) : Prop := ∀ l, Fine (x l).1

theorem ranM_pure (a : α) : RanM (V := V) (pure a) := fun _ => fine_ok a

theorem ranM_bind {x : Pkg11Bindings04.M V α} {f : α → Pkg11Bindings04.M V β} (h : RanM x) (k : ∀ a, RanM (f a)) :
    RanM (x >>= f) := by
  intro s
  show Fine (match x s with | (.ok a, s') => f a s' | (.error e, s') => (.error e, s')).1
  have hx := h s
  cases e : x s with
  | mk r s' =>
    rw [e] at hx
    cases r with
    | ok a => exact k a s'
    | error e => exact fun t ht => hx t (by cases ht; rfl)

theorem ranM_lift {r : R V α} (h : Fine r) : RanM (liftR r) := fun _ => h

/-! ## Hosts -/

/-- The conversions of values end with a value or an exception. -/
structure Convs (S : BCtx V) : Prop where
  text : ∀ v, Fine (S.text v)
  classOf : ∀ b v, Fine (S.classOf b v)
  props : ∀ v, Fine (S.props v)
  includes : ∀ v x, Fine (S.includesOther v x)

/-- Every operation of the host ends with a value or an exception, and the snippets and components that values are belong to
    the program. -/
structure Host.Total (H : Host V σ) (P : Prog) : Prop where
  convs : Convs H.S
  ev : ∀ sc e, Ran (H.ev sc e)
  call : ∀ f vs, Ran (H.call f vs)
  pat : ∀ sc p v, Ran (H.pat sc p v)
  params : ∀ sc p vs, Ran (H.params sc p vs)
  list : ∀ v, Ran (H.list v)
  decl : ∀ sc d, Ran (H.decl sc d)
  snip : ∀ v sid own sc, H.snip? v = some (sid, own, sc) → sid < P.snips.length
  raw : ∀ v f vs, H.raw? v = some f → Ran (f vs)
  comp : ∀ v c, H.comp? v = some c → c < P.comps.length
  ignore : ∀ v, Ran (H.ignore v)
  log : ∀ vs, Ran (H.log vs)
  transform : ∀ f v, H.transform = some f → Ran (f v)
  script : ∀ c own ps, Ran (H.script c own ps)
  finals : ∀ c sc, Ran (H.finals c sc)
  assign : ∀ sc e v, Ran (H.assign sc e v)

/-! ## Start tags: every value that `startTag` reads has been asked for -/

/-- The expressions of the parts of a value are in `Q`. -/
def ValOK (Q : Js → Prop) : AVal → Prop
  | .bool | .text _ => True
  | .expr e => Q e
  | .concat ps => ∀ e, .expr e ∈ ps → Q e

/-- The expressions that the server evaluates in an item are in `Q`. -/
def ItemOK (Q : Js → Prop) (silent : String → Bool) : BItem → Prop
  | .plain (.attr _ v) | .plain (.classAttr v _) | .plain (.styleAttr v) | .plain (.styleDir _ v _) => ValOK Q v
  | .plain (.classDir _ e) | .spread e => Q e
  | .plain (.event _ _) => True
  | .bind n b => silent n = true ∨ ∃ e, b = .place e ∧ Q e

section tag
variable {S : BCtx V} (hS : Convs S) {sc : Scope V} {Q : Js → Prop} (hQ : ∀ e, Q e → Fine (S.eval sc e))
include hS hQ

theorem fine_textRun : ∀ ps : List TPart, (∀ e, .expr e ∈ ps → Q e) → Fine (textRun S.srv sc ps)
  | [], _ => fine_pure _
  | .text _ :: ps, h => fine_bind (fine_textRun ps fun e he => h e (List.mem_cons_of_mem _ he)) fun _ _ => fine_pure _
  | .expr e :: ps, h => fine_bind (hQ e (h e List.mem_cons_self)) fun v _ => fine_bind (hS.text v) fun _ _ =>
      fine_bind (fine_textRun ps fun e he => h e (List.mem_cons_of_mem _ he)) fun _ _ => fine_pure _

theorem fine_attrValue {v : AVal} (h : ValOK Q v) : Fine (attrValue S.srv sc v) := by
  cases v with
  | bool => exact fine_pure _
  | text s => exact fine_pure _
  | expr e => exact hQ e h
  | concat ps => exact fine_bind (fine_textRun hS hQ ps h) fun _ _ => fine_pure _

omit hQ in
theorem fine_styleBaseV (v : V) : Fine (styleBaseV S.srv v) := by
  unfold styleBaseV
  split
  · exact fine_pure _
  · exact fine_bind (hS.text v) fun _ _ => fine_pure _

omit hQ in
theorem fine_serialize (b : Bool) (n : String) (v : V) : Fine (serializeAttr S.toSCtx b n v) := by
  unfold serializeAttr
  simp only []
  split
  · exact fine_pure _
  · split
    · exact fine_pure _
    · split
      · exact fine_pure _
      · exact fine_bind (hS.text _) fun _ _ => fine_pure _

omit hQ in
theorem fine_mkEntry (ns : Ns) (tag nm : String) (b : Bool) (w w' : V) : Fine (mkEntry S ns tag nm b w w') := by
  refine fine_bind ?_ fun _ _ => fine_pure _
  unfold entryOut
  split
  · exact fine_pure _
  · exact fine_serialize hS _ _ _

omit hQ in
theorem fine_spreadStep (ns : Ns) (tag : String) (acc : Start V) (p : String × V) : Fine (spreadStep S ns tag acc p) := by
  unfold spreadStep
  split
  · exact fine_pure _
  · split
    · exact fine_bind (hS.classOf _ _) fun _ _ => fine_pure _
    · split
      · exact fine_bind (fine_styleBaseV hS _) fun _ _ => fine_pure _
      · exact fine_bind (fine_mkEntry hS _ _ _ _ _ _) fun _ _ => fine_pure _

omit hS hQ in
theorem fine_foldlM {γ δ : Type} {f : γ → δ → R V γ} (h : ∀ a b, Fine (f a b)) : ∀ (l : List δ) (a : γ), Fine (l.foldlM f a)
  | [], _ => fine_pure _
  | b :: l, a => by rw [List.foldlM_cons]; exact fine_bind (h a b) fun a' _ => fine_foldlM h l a'

theorem fine_attrStep (spread : Bool) (acc : AttrAcc V) {a : RAttr} (ha : ItemOK Q (fun _ => false) (.plain a))
    (hn : ∀ n v, a ≠ .attr n v) (he : ∀ t e, a ≠ .event t e) : Fine (attrStep S.srv spread sc acc a) := by
  cases a with
  | attr n v => exact absurd rfl (hn n v)
  | event t e => exact absurd rfl (he t e)
  | classAttr v c =>
    have k1 : Fine (attrValue S.srv sc v) := fine_attrValue hS hQ ha
    have k2 : Fine (classBase S.srv sc c v) := by
      unfold classBase
      split
      · exact fine_pure _
      · exact fine_pure _
      · exact fine_bind (hQ _ ha) fun w _ => hS.classOf _ _
      · exact fine_bind (fine_textRun hS hQ _ ha) fun _ _ => fine_pure _
    cases spread <;> cases v
    case false.bool => exact fine_bind k2 fun _ _ => fine_bind (hS.classOf _ _) fun _ _ => fine_pure _
    case false.text | false.expr | false.concat =>
      exact fine_bind k2 fun _ _ => fine_bind (fine_pure _) fun _ _ => fine_pure _
    all_goals
      exact fine_bind k1 fun _ _ => fine_bind (hS.classOf _ _) fun _ _ => fine_bind (fine_pure _) fun _ _ => fine_pure _
  | styleAttr v =>
    cases spread
    · refine fine_bind (?_ : Fine (styleBase S.srv sc v)) fun _ _ => fine_pure _
      unfold styleBase
      split
      · exact fine_pure _
      · exact fine_pure _
      · exact fine_bind (hQ _ ha) fun w _ => fine_styleBaseV hS _
      · exact fine_bind (fine_textRun hS hQ _ ha) fun _ _ => fine_pure _
    · exact fine_bind (fine_attrValue hS hQ ha) fun w _ => fine_bind (fine_styleBaseV hS _) fun _ _ => fine_pure _
  | classDir n e => exact fine_bind (hQ e ha) fun _ _ => fine_pure _
  | styleDir n v i =>
    refine fine_bind (fine_attrValue hS hQ ha) fun w _ => ?_
    split
    · exact fine_pure _
    · exact fine_bind (hS.text _) fun _ _ => fine_pure _

omit hQ in
theorem fine_textContent (area : Bool) (v : V) : Fine (textContent S area v) := by
  unfold textContent
  split
  · exact fine_pure _
  · exact fine_bind (hS.text _) fun _ _ => fine_pure _

theorem ran_bindStep (ns : Ns) (tag : String) {items : List BItem} (hv : ∀ v, valueAttr items = some v → ValOK Q v)
    (acc : Start V) {n : String} {b : BExpr} (h : ItemOK Q (silentBind tag items) (.bind n b)) :
    RanM (bindStep S ns tag items sc acc n b) := by
  unfold bindStep
  split
  · exact ranM_pure _
  rename_i h1
  split
  · exact ranM_pure _
  rename_i h2
  have hb : silentBind tag items n = (n == "group" && (valueAttr items).isNone) := by
    unfold silentBind
    have e1 : serverNo.contains n = false := by simpa using h1
    have e2 : (n == "value" && tag == "input" && staticText "type" items == some "file") = false := by
      rw [Bool.eq_false_iff]; intro hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact h2 ⟨hc.1.1, hc.1.2, hc.2⟩
    rw [e1, e2, Bool.false_or, Bool.false_or]
  have hp : (n == "group" && (valueAttr items).isNone) = false → RanM (bindVal S sc b) := by
    intro hf
    rcases h with h | ⟨e, rfl, he⟩
    · rw [hb, hf] at h; cases h
    · exact ranM_lift (hQ e he)
  split
  · rename_i hg
    split
    · exact ranM_pure _
    · rename_i a ha
      refine ranM_bind (hp (by simp [ha])) fun sv => ranM_bind (ranM_lift (fine_attrValue hS hQ (hv a ha))) fun g => ?_
      refine ranM_bind (ranM_lift ?_) fun _ => ranM_pure _
      split
      · split
        · exact fine_pure _
        · unfold includes
          split
          · exact fine_pure _
          · exact hS.includes _ _
      · exact fine_pure _
  · rename_i hg
    refine ranM_bind (hp (by simp [hg])) fun sv => ?_
    split
    · exact ranM_bind (ranM_lift (fine_textContent hS _ _)) fun _ => ranM_pure _
    · split
      · split
        · exact ranM_bind (ranM_lift (hS.text _)) fun _ => ranM_pure _
        · exact ranM_pure _
      · exact ranM_bind (ranM_lift (fine_mkEntry hS _ _ _ _ _ _)) fun _ => ranM_pure _

theorem ran_steps (ns : Ns) (tag : String) (spread : Bool) {items : List BItem}
    (hv : ∀ v, valueAttr items = some v → ValOK Q v) :
    ∀ (is : List BItem) (acc : Start V), (∀ i ∈ is, ItemOK Q (silentBind tag items) i) →
      RanM (Pkg11Bindings04.steps S ns tag spread items sc is acc)
  | [], _, _ => ranM_pure _
  | i :: is, acc, h => by
    refine ranM_bind ?_ fun acc' => ran_steps ns tag spread hv is acc' fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi := h i List.mem_cons_self
    cases i with
    | spread e =>
      exact ranM_lift (fine_bind (hQ e hi) fun o _ => fine_bind (hS.props o) fun ps _ =>
        fine_foldlM (fine_spreadStep hS ns tag) ps acc)
    | bind n b => exact ran_bindStep hS hQ ns tag hv acc hi
    | plain a =>
      cases a with
      | attr n v =>
        exact ranM_lift (fine_bind (fine_attrValue hS hQ hi) fun w _ =>
          fine_bind (fine_mkEntry hS _ _ _ _ _ _) fun _ _ => fine_pure _)
      | event t e => exact ranM_pure _
      | _ => exact ranM_lift (fine_bind (fine_attrStep hS hQ spread acc.rest hi (by simp) (by simp)) fun _ _ => fine_pure _)

end tag

/-- The expression that reads the k-th value, for a number in `K`. -/
def Asked (K : List Nat) (e : Js) : Prop := ∃ k ∈ K, e = slotE k

theorem nameParts_ok : ∀ (ps : List TPart) (k : Nat) (K : List Nat), (∀ j, j < (nameParts k ps).2.length → k + j ∈ K) →
    ∀ e, .expr e ∈ (nameParts k ps).1 → Asked K e
  | [], _, _, _, e, h => by simp [nameParts] at h
  | .text s :: ps, k, K, hK, e, h => by
    simp only [nameParts, List.mem_cons, reduceCtorEq, false_or] at h hK
    exact nameParts_ok ps k K hK e h
  | .expr x :: ps, k, K, hK, e, h => by
    simp only [nameParts, List.mem_cons, TPart.expr.injEq, List.length_cons] at h hK
    rcases h with rfl | h
    · exact ⟨k, by simpa using hK 0 (by omega), rfl⟩
    · exact nameParts_ok ps (k + 1) K (fun j hj => by have := hK (j + 1) (by omega); rwa [Nat.add_assoc, Nat.add_comm 1 j]) e h

theorem nameVal_ok (v : AVal) (k : Nat) (K : List Nat) (hK : ∀ j, j < (nameVal k v).2.length → k + j ∈ K) :
    ValOK (Asked K) (nameVal k v).1 := by
  cases v with
  | bool => trivial
  | text s => trivial
  | expr e => exact ⟨k, by simpa using hK 0 (by simp [nameVal]), rfl⟩
  | concat ps => exact nameParts_ok ps k K hK

theorem nameItem_ok (silent : String → Bool) (i : BItem) (k : Nat) (K : List Nat)
    (hK : ∀ j, j < (nameItem silent k i).2.length → k + j ∈ K) : ItemOK (Asked K) silent (nameItem silent k i).1 := by
  cases i with
  | plain a =>
    cases a with
    | classDir n e => exact ⟨k, by simpa using hK 0 (by simp [nameItem]), rfl⟩
    | event t e => trivial
    | _ => exact nameVal_ok _ k K hK
  | spread e => exact ⟨k, by simpa using hK 0 (by simp [nameItem]), rfl⟩
  | bind n b =>
    by_cases h : silent n = true
    · simp only [nameItem, h, ite_true]
      exact .inl h
    · simp only [nameItem, h, ite_false, Bool.false_eq_true] at hK ⊢
      exact .inr ⟨_, rfl, k, by simpa using hK 0 (by simp), rfl⟩

/-- Every named item reads only values that are asked for. -/
theorem nameItems_ok (tag : String) (silent : String → Bool) : ∀ (is : List BItem) (k : Nat) (K : List Nat),
    (∀ q ∈ (nameItems tag silent k is).2.1 ++ (nameItems tag silent k is).2.2, q.1 ∈ K) →
    ∀ i ∈ (nameItems tag silent k is).1, ItemOK (Asked K) silent i
  | [], _, _, _, i, h => by simp [nameItems] at h
  | x :: is, k, K, hK, i, h => by
    simp only [nameItems, List.mem_cons] at h
    have hq : ∀ j, j < (nameItem silent k x).2.length → k + j ∈ K := by
      intro j hj
      have hm : (k + j, (nameItem silent k x).2[j]) ∈
          (List.range (nameItem silent k x).2.length).zipWith (fun j a => (k + j, a)) (nameItem silent k x).2 := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simpa using hj, by simp⟩
      refine hK (k + j, (nameItem silent k x).2[j]) ?_
      simp only [nameItems]
      split <;> simp only [List.mem_append] <;> simp [hm]
    have hr : ∀ q ∈ (nameItems tag silent (k + (nameItem silent k x).2.length) is).2.1 ++
        (nameItems tag silent (k + (nameItem silent k x).2.length) is).2.2, q.1 ∈ K := by
      intro q hq
      refine hK q ?_
      simp only [nameItems]
      rw [List.mem_append] at hq
      split <;> simp only [List.mem_append] <;> rcases hq with hq | hq <;> simp [hq]
    rcases h with rfl | h
    · exact nameItem_ok silent x k K hq
    · exact nameItems_ok tag silent is _ K hr i h

/-- Naming the expressions keeps the static text of an attribute and the presence of a `value` attribute. -/
theorem nameItems_static (tag nm : String) (silent : String → Bool) : ∀ (is : List BItem) (k : Nat),
    staticText nm (nameItems tag silent k is).1 = staticText nm is ∧
      (valueAttr (nameItems tag silent k is).1).isNone = (valueAttr is).isNone
  | [], _ => ⟨rfl, rfl⟩
  | i :: is, k => by
    obtain ⟨h1, h2⟩ := nameItems_static tag nm silent is (k + (nameItem silent k i).2.length)
    simp only [nameItems]
    cases i with
    | spread e => exact ⟨h1, h2⟩
    | bind n b =>
      simp only [nameItem] at h1 h2 ⊢
      split <;> rename_i hs <;> simp only [hs, ite_true, ite_false, Bool.false_eq_true] at h1 h2 <;> exact ⟨h1, h2⟩
    | plain a =>
      cases a with
      | attr n v =>
        simp only [nameItem] at h1 h2 ⊢
        refine ⟨?_, ?_⟩
        · cases v <;> simp only [nameVal, staticText] at h1 ⊢ <;> first | exact h1 | rw [h1]
        · simp only [valueAttr]
          split
          · rfl
          · exact h2
      | _ => exact ⟨h1, h2⟩

theorem valueAttr_mem : ∀ {is : List BItem} {v : AVal}, valueAttr is = some v → ∃ n, .plain (.attr n v) ∈ is
  | i :: is, v, h => by
    unfold valueAttr at h
    split at h
    · cases h
    · rename_i n w js heq
      cases heq
      split at h
      · cases h; exact ⟨n, List.mem_cons_self⟩
      · obtain ⟨m, hm⟩ := valueAttr_mem h; exact ⟨m, List.mem_cons_of_mem _ hm⟩
    · rename_i j js _ heq
      cases heq
      obtain ⟨m, hm⟩ := valueAttr_mem h; exact ⟨m, List.mem_cons_of_mem _ hm⟩

section host
variable {P : Prog} {H : Host V σ} (hH : H.Total P)
include hH

theorem ran_answers (sc : Scope V) : ∀ as : List (Nat × Ask), Ran (answers H sc as)
  | [] => ran_pure _
  | (k, a) :: as => by
    cases a with
    | ev e => exact ran_bind (hH.ev _ _) fun v _ => ran_bind (ran_answers sc as) fun _ _ => ran_pure _
    | get g => exact ran_bind (hH.ev _ _) fun f _ => ran_bind (hH.call _ _) fun v _ =>
        ran_bind (ran_answers sc as) fun _ _ => ran_pure _

omit hH in
/-- The answers have a value for each number that is asked for. -/
theorem answers_lookup (sc : Scope V) : ∀ (as : List (Nat × Ask)) {s s' : σ} {r : Scope V},
    answers H sc as s = (.ok r, s') → ∀ q ∈ as, ∃ v, r.lookup (slot q.1) = some (.val v)
  | [], _, _, _, _, q, hq => by cases hq
  | (k, a) :: as, s, s', r, h, q, hq => by
    have key : ∃ v r' s1, r = (slot k, Bind.val v) :: r' ∧ answers H sc as s1 = (.ok r', s') := by
      cases a with
      | ev e =>
        obtain ⟨v, s1, -, h⟩ := mo_ok h
        obtain ⟨r', s2, h2, h⟩ := mo_ok h
        cases h
        exact ⟨v, r', s1, rfl, h2⟩
      | get g =>
        obtain ⟨f, s0, -, h⟩ := mo_ok h
        obtain ⟨v, s1, -, h⟩ := mo_ok h
        obtain ⟨r', s2, h2, h⟩ := mo_ok h
        cases h
        exact ⟨v, r', s1, rfl, h2⟩
    obtain ⟨v, r', s1, rfl, h2⟩ := key
    by_cases hk : slot q.1 = slot k
    · exact ⟨v, by rw [hk]; simp [List.lookup]⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd rfl hk
      · obtain ⟨w, hw⟩ := answers_lookup sc as h2 q hq
        refine ⟨w, ?_⟩
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hk]
        exact hw

/-- A start tag ends with a value or an exception: every value that it reads has been asked for. -/
theorem ran_tag (ns : Ns) (name : String) (dyn : Bool) (items : List Item) (sc : Scope V) :
    Ran (tag H ns name dyn items sc) := by
  unfold tag
  simp only []
  refine ran_bind (ran_answers hH sc _) fun vs ⟨s, s', hvs⟩ => ran_bind (ran_lift ?_) fun _ _ => ran_pure _
  generalize hn : nameItems name (silentBind name (active items)) 0 (active items) = n at hvs ⊢
  let K := (n.2.1 ++ n.2.2).map (·.1)
  have hitem : ∀ i ∈ n.1, ItemOK (Asked K) (silentBind name (active items)) i := by
    subst hn
    exact nameItems_ok name _ (active items) 0 K fun q hq => List.mem_map_of_mem hq
  have hsil : silentBind name (active items) = silentBind name n.1 := by
    subst hn
    obtain ⟨h1, h2⟩ := nameItems_static name "type" (silentBind name (active items)) (active items) 0
    funext x
    unfold silentBind at h1 h2 ⊢
    rw [h1, h2]
  have hQ : ∀ e, Asked K e → Fine ((named H.S).eval vs e) := by
    rintro e ⟨k, hk, rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨v, hv⟩ := answers_lookup sc _ hvs q hq
    show Fine (match vs.lookup (slot q.1) with | some (.val v) => .ok v | _ => _)
    rw [hv]
    exact fine_ok _
  have hC : Convs (named H.S) := ⟨hH.convs.text, hH.convs.classOf, hH.convs.props, hH.convs.includes⟩
  refine ran_steps hC hQ ns name _ (fun v hv => ?_) n.1 {} (fun i hi => hsil ▸ hitem i hi) []
  obtain ⟨m, hm⟩ := valueAttr_mem hv
  exact hitem _ hm

/-! ## The other operations -/

theorem ran_run (sc : Scope V) : ∀ ps : List TPart, Ran (run H sc ps)
  | [] => ran_pure _
  | .text _ :: ps => ran_bind (ran_run sc ps) fun _ _ => ran_pure _
  | .expr _ :: ps => ran_bind (hH.ev _ _) fun v _ => ran_bind (ran_lift (hH.convs.text v)) fun _ _ =>
      ran_bind (ran_run sc ps) fun _ _ => ran_pure _

theorem ran_runVal (sc : Scope V) (ps : List TPart) : Ran (runVal H sc ps) := by
  unfold runVal
  split
  · exact ran_bind (hH.ev _ _) fun v _ => ran_bind (ran_lift (hH.convs.text v)) fun _ _ => ran_pure _
  · exact ran_bind (ran_run hH sc _) fun _ _ => ran_pure _

theorem ran_aval (sc : Scope V) (v : AVal) : Ran (aval H sc v) := by
  cases v with
  | bool => exact ran_pure _
  | text s => exact ran_pure _
  | expr e => exact hH.ev _ _
  | concat ps => exact ran_bind (ran_run hH sc _) fun _ _ => ran_pure _

theorem ran_evs (sc : Scope V) : ∀ es : List Js, Ran (evs H sc es)
  | [] => ran_pure _
  | _ :: es => ran_bind (hH.ev _ _) fun _ _ => ran_bind (ran_evs sc es) fun _ _ => ran_pure _

theorem ran_tagName (v : V) : Ran (tagName H v) := by
  refine ran_bind (ran_lift (hH.convs.text v)) fun t _ => ?_
  split
  · exact ran_pure _
  · exact ran_throw _

theorem ran_consts : ∀ (ns : List Nd) (sc : Scope V), Ran (consts H sc ns)
  | [], _ => ran_pure _
  | n :: ns, sc => by
    cases n <;> first
      | exact ran_consts ns sc
      | exact ran_bind (hH.ev _ _) fun _ _ => ran_bind (hH.pat _ _ _) fun _ _ => ran_consts ns _
      | exact ran_bind (hH.decl _ _) fun _ _ => ran_consts ns _

theorem ran_fragSc (own : Nat) (sc : Scope V) (ns : List Nd) : Ran (fragSc H own sc ns) :=
  ran_bind (ran_consts hH ns sc) fun _ _ => ran_pure _

theorem ran_itemSc (sc : Scope V) (c : Option Js) (i : Option String) (x : V) (j : Nat) : Ran (itemSc H sc c i x j) := by
  cases c with
  | none => exact ran_bind (ran_pure _) fun _ _ => ran_pure _
  | some p => exact ran_bind (hH.pat _ _ _) fun _ _ => ran_pure _

theorem ran_patSc (sc : Scope V) (p : Option Js) (v : V) : Ran (patSc H sc p v) := by
  cases p with
  | none => exact ran_bind (ran_pure _) fun _ _ => ran_pure _
  | some p => exact ran_bind (hH.pat _ _ _) fun _ _ => ran_pure _

theorem ran_snipSc (own : Nat) (clo : Scope V) (d : SnipD) (vs : List V) : Ran (snipSc H own clo d vs) := by
  unfold snipSc
  simp only []
  cases d.params with
  | none => exact ran_bind (ran_pure _) fun _ _ => ran_pure _
  | some p => exact ran_bind (hH.params _ _ _) fun _ _ => ran_pure _

theorem ran_attrProps (sc : Scope V) : ∀ (is : List CItem) (ps : List (String × V)), Ran (attrProps H sc is ps)
  | [], _ => ran_pure _
  | i :: is, ps => by
    cases i with
    | attr n v => exact ran_bind (ran_aval hH sc v) fun _ _ => ran_attrProps sc is _
    | spread e => exact ran_bind (hH.ev _ _) fun v _ => ran_bind (ran_lift (hH.convs.props v)) fun _ _ => ran_attrProps sc is _
    | _ => exact ran_attrProps sc is ps

theorem ran_bindProps (sc : Scope V) : ∀ (is : List CItem) (ps : List (String × V)) (bs : List (Back V)),
    Ran (bindProps H sc is ps bs)
  | [], _, _ => ran_pure _
  | i :: is, ps, bs => by
    cases i with
    | bind n b =>
      cases b with
      | place e => exact ran_bind (hH.ev _ _) fun _ _ => ran_bindProps sc is _ _
      | fn g s => exact ran_bind (hH.ev _ _) fun _ _ => ran_bind (hH.ev _ _) fun _ _ => ran_bind (hH.call _ _) fun _ _ =>
          ran_bindProps sc is _ _
    | _ => exact ran_bindProps sc is ps bs

theorem ran_props (own : Nat) (sc : Scope V) (is : List CItem) (ss : List (String × Nat)) (k : Option Nat) :
    Ran (props H own sc is ss k) :=
  ran_bind (ran_attrProps hH sc is []) fun _ _ => ran_bind (ran_bindProps hH sc is _ []) fun _ _ => ran_pure _

theorem ran_callee (sc : Scope V) (c : Js) (d : Bool) : Ran (callee H sc c d) := by
  refine ran_bind (hH.ev _ _) fun v _ => ?_
  split
  · exact ran_pure _
  · split
    · exact ran_pure _
    · exact ran_throw _

theorem callee_range {sc : Scope V} {c : Js} {d : Bool} {cid : Nat} {s s' : σ} (h : callee H sc c d s = (.ok (some cid), s')) :
    cid < P.comps.length := by
  obtain ⟨v, s1, -, h⟩ := mo_ok h
  split at h
  · cases h
  · cases hc : H.comp? v with
    | some c' =>
      rw [hc] at h
      cases h
      exact hH.comp _ _ hc
    | none => rw [hc] at h; cases h

theorem ran_writeBack (sc : Scope V) (fs : List (String × V)) : ∀ bs : List (Back V), Ran (writeBack H sc fs bs)
  | [] => ran_pure _
  | b :: bs => by
    have k : ∀ on : Bool, Ran (writeBack H sc fs bs >>= fun r => pure (on || r)) :=
      fun _ => ran_bind (ran_writeBack sc fs bs) fun _ _ => ran_pure _
    unfold writeBack
    cases b <;> simp only []
    all_goals
      split
      · split
        · exact ran_bind (ran_pure _) fun _ _ => k _
        · first
          | exact ran_bind (ran_bind (hH.assign _ _ _) fun _ _ => ran_pure _) fun _ _ => k _
          | exact ran_bind (ran_bind (hH.call _ _) fun _ _ => ran_pure _) fun _ _ => k _
      · exact ran_bind (ran_pure _) fun _ _ => k _

theorem ran_after (cid : Nat) (sc psc : Scope V) (bs : List (Back V)) : Ran (after H cid sc psc bs) :=
  ran_bind (hH.finals _ _) fun _ _ => ran_writeBack hH _ _ _

theorem ran_customProps (sc : Scope V) : ∀ ps : List (String × AVal), Ran (customProps H sc ps)
  | [] => ran_pure _
  | (n, v) :: ps => by
    refine ran_bind (ran_aval hH sc v) fun w _ => ?_
    simp only []
    split
    · exact ran_bind (ran_pure _) fun _ _ => ran_bind (ran_customProps sc ps) fun _ _ => ran_pure _
    · exact ran_bind (ran_lift (hH.convs.text _)) fun _ _ => ran_bind (ran_pure _) fun _ _ =>
        ran_bind (ran_customProps sc ps) fun _ _ => ran_pure _

theorem ran_target (sc : Scope V) (f : Js) (args : List Js) (o : Bool) : Ran (target H sc f args o) := by
  refine ran_bind (hH.ev _ _) fun v _ => ?_
  split
  · exact ran_pure _
  · exact ran_bind (ran_evs hH sc args) fun _ _ => ran_pure _

theorem ran_sprop (own : Nat) (sc : Scope V) (p : SProp) : Ran (sprop H own sc p) := by
  cases p with
  | none => exact ran_pure _
  | snip s => exact ran_pure _
  | attr e => exact ran_bind (hH.ev _ _) fun _ _ => ran_pure _

/-! ## The renderer meets only its bound -/

omit hH in
/-- The step ended, or met the bound on nested steps. -/
def Bounded (r : Ret V σ) : Prop := ∀ s, r.1 = some (.model s) → s = "too many nested steps"

omit hH in
theorem bd_done (m : Mem V σ) : Bounded (done m) := fun _ h => by cases h

omit hH in
theorem bd_throw (v : V) (m : Mem V σ) : Bounded (some (.js v), m) := fun _ h => by cases h

omit hH in
theorem bd_js {x : Mo σ V α} {m : Mem V σ} {f : α → Mem V σ → Ret V σ} (h : Ran x)
    (k : ∀ a s, x m.w.st = (.ok a, s) → Bounded (f a (m.put s))) : Bounded (js x m f) := by
  have hx := h m.w.st
  cases e : x m.w.st with
  | mk r s =>
    rw [e] at hx
    cases r with
    | ok a => rw [js_ok e]; exact k a s e
    | error e' =>
      rw [js_err e]
      intro t ht
      cases ht
      exact absurd rfl (hx t)

omit hH in
theorem bd_next {r : Ret V σ} {f : Mem V σ → Ret V σ} (h : Bounded r) (k : ∀ m, Bounded (f m)) : Bounded (next r f) := by
  obtain ⟨e, m⟩ := r
  cases e with
  | none => exact k m
  | some e => exact h

variable {M : Markers}

omit hH in
theorem bd_block (b : Branch) (m : Mem V σ) {go : Mem V σ → Ret V σ} (h : ∀ m, Bounded (go m)) : Bounded (block M b m go) :=
  bd_next (h _) fun _ => bd_done _

omit hH in
theorem bd_buffer (sel : Option (Sel V)) (rc : Bool) (m : Mem V σ) {go : Mem V σ → Ret V σ} {f : Str → Mem V σ → Ret V σ}
    (h : ∀ m, Bounded (go m)) (k : ∀ s m, Bounded (f s m)) : Bounded (inBuffer sel rc m go f) :=
  bd_next (h _) fun _ => k _ _

/-- The component of an instance is one of the program. -/
def JobOK (P : Prog) : Job V → Prop
  | .inst cid _ _ _ _ => cid < P.comps.length
  | _ => True

theorem bd_node {rec : Job V → Mem V σ → Ret V σ} (ih : ∀ j, JobOK P j → ∀ m, Bounded (rec j m)) (own : Nat) (sc : Scope V)
    (m : Mem V σ) (n : Nd) : Bounded (node H M rec own sc m n) := by
  cases n with
  | text ps => exact bd_js (ran_run hH sc ps) fun _ _ _ => bd_done _
  | comment d => exact bd_done _
  | html e => exact bd_js (ran_run hH sc _) fun _ _ _ => bd_done _
  | elem ns name items hash kids => exact ih _ (by exact trivial) _
  | dyn ns e items hash kids =>
    refine bd_js (hH.ev _ _) fun v _ _ => ?_
    split
    · exact bd_js (ran_tagName hH v) fun _ _ _ => bd_block _ _ (ih _ (by exact trivial))
    · exact bd_block _ _ bd_done
  | ifb e a b =>
    refine bd_js (hH.ev _ _) fun v _ _ => ?_
    split <;> exact bd_block _ _ (ih _ (by exact trivial))
  | each e c i k b f =>
    refine bd_js (hH.ev _ _) fun v _ _ => bd_js (hH.list v) fun xs _ _ => ?_
    split <;> exact bd_block _ _ (ih _ (by exact trivial))
  | key e b => exact bd_block _ _ (ih _ (by exact trivial))
  | await e p tp tb cp cb =>
    refine bd_js (hH.ev _ _) fun v _ _ => ?_
    split
    · exact bd_js (hH.ignore v) fun _ _ _ => bd_block _ _ (ih _ (by exact trivial))
    · exact bd_js (ran_patSc hH sc tp v) fun _ _ _ => bd_block _ _ (ih _ (by exact trivial))
  | snippet n sid => exact bd_done _
  | const p i => exact bd_done _
  | decl d => exact bd_done _
  | silent is => exact bd_done _
  | debug es => exact bd_js (ran_evs hH sc es) fun vs _ _ => bd_js (hH.log vs) fun _ _ _ => bd_done _
  | render f as o =>
    refine bd_js (ran_target hH sc f as o) fun t _ _ => ?_
    split
    · exact bd_done _
    · exact bd_block _ _ (ih _ (by exact trivial))
  | comp c d is ss k =>
    refine bd_js (ran_callee hH sc c d) fun t _ ht => ?_
    split
    · exact bd_done _
    · exact bd_js (ran_props hH own sc is ss k) fun _ _ _ => bd_block _ _ (ih _ (callee_range hH ht))
  | slot n is fb =>
    refine bd_js (ran_attrProps hH sc is []) fun ps _ _ => ?_
    split <;> exact bd_block _ _ (ih _ (by exact trivial))
  | wrap g ps ks =>
    exact bd_js (ran_customProps hH sc ps) fun _ _ _ => bd_buffer _ _ _ (ih _ (by exact trivial)) fun _ _ => bd_done _
  | boundary p f ks =>
    refine bd_js (ran_sprop hH own sc f) fun fv _ _ => bd_js (ran_sprop hH own sc p) fun pv s' _ => ?_
    have hi : JobOK P (inner H own sc ks pv) := by
      unfold inner; split
      · split <;> trivial
      · trivial
    have k := fun m => ih (inner H own sc ks pv) hi m
    split
    · exact bd_done _
    · simp only []
      split
      · exact bd_throw _ _
      · rename_i g tr hh
        refine bd_js ?_ fun _ _ _ => bd_block _ _ (ih _ (by exact trivial))
        unfold handler at hh
        split at hh
        · split at hh
          · obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp hh
            cases he
            exact hH.transform _ _ ht
          · cases hh
        · cases hh
    · rename_i e m1 _ he
      have := k _ |> fun h => he ▸ h
      exact this
  | head ks => exact bd_next (ih _ (by exact trivial) _) fun _ => bd_done _
  | title ps => exact bd_js (ran_run hH sc ps) fun _ _ _ => bd_done _

theorem bd_elem {rec : Job V → Mem V σ → Ret V σ} (ih : ∀ j, JobOK P j → ∀ m, Bounded (rec j m)) (own : Nat) (sc : Scope V)
    (ns : Ns) (name : String) (d : Bool) (items : List Item) (hash : Option String) (kids : List Nd) (m : Mem V σ) :
    Bounded (elemStep H rec own sc ns name d items hash kids m) := by
  refine bd_js (ran_tag hH ns name d items sc) fun t _ _ => ?_
  simp only []
  split
  · exact bd_done _
  · exact bd_done _
  · exact bd_js (ran_runVal hH sc _) fun _ _ _ => bd_done _
  · exact bd_buffer _ _ _ (ih _ (by exact trivial)) fun _ _ => bd_done _
  · exact bd_buffer _ _ _ (ih _ (by exact trivial)) fun _ _ => bd_done _

theorem bd_step {rec : Job V → Mem V σ → Ret V σ} (ih : ∀ j, JobOK P j → ∀ m, Bounded (rec j m)) (j : Job V)
    (hj : JobOK P j) (m : Mem V σ) : Bounded (step P H M rec j m) := by
  cases j with
  | frag own sc ns => exact bd_js (ran_fragSc hH own sc ns) fun _ _ _ => ih _ (by exact trivial) _
  | nodes own sc ns =>
    cases ns with
    | nil => exact bd_done _
    | cons n ns => exact bd_next (ih _ (by exact trivial) _) (ih _ (by exact trivial))
  | node own sc n => exact bd_node hH ih own sc m n
  | rows own sc c i b xs j =>
    cases xs with
    | nil => exact bd_done _
    | cons x xs => exact bd_js (ran_itemSc hH sc c i x j) fun _ _ _ => bd_next (ih _ (by exact trivial) _) fun _ => ih _ (by exact trivial) _
  | elem own sc ns name d items hash kids => exact bd_elem hH ih own sc ns name d items hash kids m
  | call v vs =>
    unfold step
    simp only []
    split
    · rename_i sid own clo hv
      rw [List.getElem?_eq_getElem (hH.snip _ _ _ _ hv)]
      exact bd_js (ran_snipSc hH own clo _ vs) fun _ _ _ => ih _ (by exact trivial) _
    · split
      · rename_i f hf
        exact bd_js (ran_bind (hH.raw _ _ _ hf) fun _ _ => ran_pure _) fun _ _ _ => bd_done _
      · exact bd_throw _ _
  | inst cid ps own psc bs =>
    unfold step
    simp only []
    rw [List.getElem?_eq_getElem hj]
    exact bd_js (hH.script _ _ _) fun _ _ _ => bd_next (ih _ (by exact trivial) _) fun _ => bd_js (ran_after hH _ _ _ _) fun _ _ _ =>
      bd_done _
  | tmpl own sc b =>
    refine bd_next (ih _ (by exact trivial) _) fun m1 => ?_
    split
    · exact ih _ (by exact trivial) _
    · exact bd_done _

/-- The only error of the renderer that is no JavaScript exception is its bound on nested steps. -/
theorem exec_bounded : ∀ (n : Nat) (j : Job V), JobOK P j → ∀ m : Mem V σ, Bounded (exec P H M n j m)
  | 0, _, _, _ => fun s h => by cases h; rfl
  | n + 1, j, hj, m => bd_step hH (exec_bounded n) j hj m

end host

/-! ## Every component has an output, an exception, or a rendering without end -/

/-- **No case is left out** (conformance.profile.ssr, sec-ssr-construct-output): for every component of a program, with any
    constructs, and every host whose operations end with a value or an exception, the document (`Spec`) gives an output or an
    exception, unless the rendering does not end: then the renderer meets every bound on nested steps. With `render_total` and
    `render_throws`, `render` gives that output or exception. -/
theorem render_outcome {T : Type} (P : Prog) (M : Markers) (Hm : Api.Mode → Host V σ) (S0 : Start0 V σ T) (hM : M.Spec)
    (mo : Api.Mode) (hH : (Hm mo).Total P) {cid : Nat} (hc : cid < P.comps.length) (ps : List (String × V)) :
    (∃ r w, Renders P (Hm mo) S0.init cid ps r w) ∨
      ∀ fuel, (content P M Hm S0 fuel cid ps mo).1 = some (.model "too many nested steps") := by
  have := okMarkers hM
  by_cases h : ∃ r w, Renders P (Hm mo) S0.init cid ps r w
  · exact .inl h
  · refine .inr fun fuel => ?_
    rcases exec_sound P (Hm mo) M fuel (.inst cid ps 0 [] []) { w := { st := S0.init } } with ⟨s, hs⟩ | ⟨r, h1, -⟩
    · have hb := exec_bounded hH (M := M) fuel (.inst cid ps 0 [] []) hc { w := { st := S0.init } } s hs
      subst hb
      exact hs
    · exact absurd ⟨r, _, h1⟩ h

end SvelteSSR.Pkg00Front15
