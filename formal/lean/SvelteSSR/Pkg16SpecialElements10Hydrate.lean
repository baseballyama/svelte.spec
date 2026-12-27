/-
  Annex D.7 (SvelteSSR), package 16-special-elements-10: hydration of `svelte:element` with its attributes and its
  directives (svelte-element.hydrate).

  `ssr_hydrate_all` proves the hydration of `svelte:element` with texts, attributes and event listeners in the core
  language. This module adds what the requirement says about directives, and different values on the two sides. It
  extends the templates of `Pkg18SsrHydration05.lean` with `svelte:element` (`DTm.dyn`), with `use:`, attachments
  and `bind:this`. `low` translates a template, with the values of one side, to one of that model: a
  `svelte:element` is a block (sec-hydration-markers) around one element, whose tag is the value of the tag
  expression; its attributes are applied like those of an element with a spread attribute
  (sec-svelte-element); a `bind:this` is an attachment that stores its element. So the server and the client run
  the functions `srv` and `inst` on two templates, which differ where the tags differ.

  `hydrate_element` is the theorem; `applyAll_same` says that the attributes of a claimed element are those of a
  created one.
-/
import SvelteSSR.Pkg18SsrHydration05Reqs

namespace SvelteSSR.Pkg16SpecialElements10.Hyd

open SvelteSSR.Pkg18SsrHydration05

set_option autoImplicit false

/-! ## Templates -/

/-- A directive of a `svelte:element` that runs a callback after hydration: an action, an attachment, or
    `bind:this` with the variable `x`. -/
inductive Dir where
  | action (f : Str)
  | attachment (f : Str)
  | bindThis (x : Str)
deriving Repr, DecidableEq, Inhabited

/-- A template: a text sequence, a regular element without attributes, a `svelte:element` whose tag expression is
    the variable `n`, with its attributes, directives and content, an `{#if}` block, a component instance. -/
inductive DTm where
  | text (ps : List Ex)
  | el (tag : Str) (kids : List DTm)
  | dyn (n : Str) (as : List Attr) (ds : List Dir) (kids : List DTm)
  | ifb (n : Str) (a b : List DTm)
  | comp (name : Str) (effs : List (Bool × Str)) (body : List DTm)

/-- The callback of a directive, for `Tm.el`. -/
def Dir.use : Dir → Bool × Str
  | .action f => (false, f)
  | .attachment f => (true, 'f' :: f)
  | .bindThis x => (true, 'b' :: x)

/-- The attributes of a `svelte:element`, with a spread attribute that has no own property. -/
def dAs (as : List Attr) : List Attr := as ++ [.spread []]

mutual
/-- The template with the tag `τ n` for the tag expression `n`. The content of a void element is not rendered
    (svelte-element.void). -/
def low (τ : Str → Str) : DTm → Tm
  | .text ps => .text ps
  | .el tag kids => .el tag [] [] (lowL τ kids)
  | .dyn n as ds kids => .ifb n [.el (τ n) (dAs as) (ds.map Dir.use) (if isVoid (τ n) then [] else lowL τ kids)] []
  | .ifb n a b => .ifb n (lowL τ a) (lowL τ b)
  | .comp name effs body => .comp name false effs (lowL τ body)
/-- `low` of each node. -/
def lowL (τ : Str → Str) : List DTm → List Tm
  | [] => []
  | t :: ts => low τ t :: lowL τ ts
end

mutual
/-- The tag expressions of a template. -/
def tagsOf : DTm → List Str
  | .text _ => []
  | .el _ kids => tagsOfL kids
  | .dyn n _ _ kids => n :: tagsOfL kids
  | .ifb _ a b => tagsOfL a ++ tagsOfL b
  | .comp _ _ body => tagsOfL body
/-- `tagsOf` of each node. -/
def tagsOfL : List DTm → List Str
  | [] => []
  | t :: ts => tagsOf t ++ tagsOfL ts
end

/-- The tag that a side renders for a tag expression. -/
def tagIn (ρ : Env) (n : Str) : Str := (ρ.val n).text

/-- The values of a side; the added spread attribute has no own property. -/
def env0 (ρ : Env) : Env := { ρ with obj := fun n => if n = [] then [] else ρ.obj n }

/-- The root component. -/
structure DRoot where
  name : Str := "root".toList
  effs : List (Bool × Str) := []
  body : List DTm

/-- The root with given tags. -/
def DRoot.at_ (r : DRoot) (τ : Str → Str) : Root := { name := r.name, effs := r.effs, body := lowL τ r.body }

/-- Server rendering with the values `σ`. -/
def renderD (σ : Env) (pre : Str) (r : DRoot) (s : S) : S × IT := render (env0 σ) pre (r.at_ (tagIn σ)) s
/-- `hydrate` with the values `ρ`. -/
def hydrateD (ρ : Env) (dev : Bool) (r : DRoot) (D : List DN) (s : S) : Option App :=
  Pkg18SsrHydration05.hydrate (env0 ρ) dev (r.at_ (tagIn ρ)) D s
/-- `mount` with the values `ρ`. -/
def mountD (ρ : Env) (dev : Bool) (r : DRoot) (s : S) : Option App := mount (env0 ρ) dev (r.at_ (tagIn ρ)) s

mutual
/-- The callbacks of an instance with the path of the instance or element that has them, in the order in which a
    flush runs them: those of a `svelte:element` before those of its content (use.order.svelte-element), those of a
    component instance after them (effect.order.component). A regular element has none here. -/
def cbsD (p : List Nat) : IT → List (List Nat × Cb)
  | .text _ _ _ => []
  | .el i _ _ _ use kids => (useCbs i use).map (p, ·) ++ cbsDL p 0 kids
  | .html _ _ => []
  | .ifb b kids => cbsDL (p ++ [branchIx b]) 0 kids
  | .comp _ _ effs kids => cbsDL p 0 kids ++ (effCbs effs).map (p, ·)
/-- `cbsD` of each instance, the first at position `n`. -/
def cbsDL (p : List Nat) (n : Nat) : List IT → List (List Nat × Cb)
  | [] => []
  | t :: ts => cbsD (p ++ [n]) t ++ cbsDL p (n + 1) ts
end

/-- The flush after `mountD` or `hydrateD`: it runs the callbacks that wait (`FlushRunsD`: a permutation of the queue
    of the runtime model, in which those of the content of an element come first), in the order of `cbsD`. -/
def flushD (x : App) : App := { x with s := { x.s with ran := x.s.ran ++ (cbsD [] x.root).map (·.2), queue := [] } }

/-- The variable `x` of a `bind:this` after the callbacks `l` ran: the element of the last one that stored one. -/
def refOf (l : List Cb) (x : Str) : Option Nat :=
  l.foldl (fun r c => if c.kind = .attachment ∧ c.name = 'b' :: x then c.node else r) none

/-- The sides agree on the tags: where both tags are truthy, they are the same. Nothing is required of a tag that
    is falsy on a side, and of the other values. -/
def Agree (σ ρ : Env) (r : DRoot) : Prop :=
  ∀ n ∈ tagsOfL r.body, (σ.val n).truthy = true → (ρ.val n).truthy = true → tagIn σ n = tagIn ρ n

/-! ## Tags that a side does not render do not matter -/

mutual
theorem srv_low (σ : Env) (pre : Str) (τ τ' : Str → Str) : ∀ (t : DTm) (u : Option Str) (s : S),
    (∀ n ∈ tagsOf t, (σ.val n).truthy = true → τ n = τ' n) → srv σ pre u (low τ t) s = srv σ pre u (low τ' t) s
  | .text ps, u, s, _ => rfl
  | .el tag kids, u, s, h => by
    simp only [low, srv, srvL_low σ pre τ τ' kids u _ (by simpa [tagsOf] using h)]
  | .dyn n as ds kids, u, s, h => by
    simp only [tagsOf, List.mem_cons, forall_eq_or_imp] at h
    cases ht : (σ.val n).truthy with
    | false => simp [low, srv, ht]
    | true =>
      rw [low, low, h.1 ht]
      cases hv : isVoid (τ' n) with
      | true => simp
      | false => simp only [srv, ht, srvL, srvL_low σ pre τ τ' kids u _ h.2, Bool.false_eq_true, ite_false]
  | .ifb n a b, u, s, h => by
    simp only [tagsOf, List.mem_append] at h
    simp only [low, srv, srvL_low σ pre τ τ' a u s (fun n hn => h n (.inl hn)),
      srvL_low σ pre τ τ' b u s (fun n hn => h n (.inr hn))]
  | .comp name effs body, u, s, h => by
    simp only [low, srv, srvL_low σ pre τ τ' body _ _ (by simpa [tagsOf] using h)]
theorem srvL_low (σ : Env) (pre : Str) (τ τ' : Str → Str) : ∀ (ts : List DTm) (u : Option Str) (s : S),
    (∀ n ∈ tagsOfL ts, (σ.val n).truthy = true → τ n = τ' n) → srvL σ pre u (lowL τ ts) s = srvL σ pre u (lowL τ' ts) s
  | [], _, _, _ => rfl
  | t :: ts, u, s, h => by
    simp only [tagsOfL, List.mem_append] at h
    simp only [lowL, srvL, srv_low σ pre τ τ' t u s (fun n hn => h n (.inl hn)),
      srvL_low σ pre τ τ' ts u _ (fun n hn => h n (.inr hn))]
end

mutual
theorem inst_low (ρ : Env) (dev : Bool) (τ τ' : Str → Str) : ∀ (t : DTm) (u : Option Str) (c : Cur) (s : S),
    (∀ n ∈ tagsOf t, (ρ.val n).truthy = true → τ n = τ' n) → inst ρ dev u (low τ t) c s = inst ρ dev u (low τ' t) c s
  | .text ps, u, c, s, _ => rfl
  | .el tag kids, u, c, s, h => by
    have h := instL_low ρ dev τ τ' kids u
    simp only [low, inst]
    split <;> simp only [h _ _ (by simpa [tagsOf] using ‹∀ n ∈ tagsOf (.el tag kids), _›)]
  | .dyn n as ds kids, u, c, s, h => by
    simp only [tagsOf, List.mem_cons, forall_eq_or_imp] at h
    cases ht : (ρ.val n).truthy with
    | false => simp [low, inst, ht]
    | true =>
      rw [low, low, h.1 ht]
      cases hv : isVoid (τ' n) with
      | true => simp
      | false =>
        have e : ∀ c s, instL ρ dev u [.el (τ' n) (dAs as) (ds.map Dir.use) (lowL τ kids)] c s =
            instL ρ dev u [.el (τ' n) (dAs as) (ds.map Dir.use) (lowL τ' kids)] c s := by
          intro c s
          simp only [instL, inst]
          split <;> simp only [instL_low ρ dev τ τ' kids u _ _ h.2]
        simp only [inst, e, Bool.false_eq_true, ite_false]
  | .ifb n a b, u, c, s, h => by
    simp only [tagsOf, List.mem_append] at h
    have h1 := fun c s => instL_low ρ dev τ τ' a u c s (fun n hn => h n (.inl hn))
    have h2 := fun c s => instL_low ρ dev τ τ' b u c s (fun n hn => h n (.inr hn))
    simp only [low, inst, h1, h2]
  | .comp name effs body, u, c, s, h => by
    have h := fun u c s => instL_low ρ dev τ τ' body u c s (by simpa [tagsOf] using h)
    simp only [low, inst, h]
theorem instL_low (ρ : Env) (dev : Bool) (τ τ' : Str → Str) : ∀ (ts : List DTm) (u : Option Str) (c : Cur) (s : S),
    (∀ n ∈ tagsOfL ts, (ρ.val n).truthy = true → τ n = τ' n) →
      instL ρ dev u (lowL τ ts) c s = instL ρ dev u (lowL τ' ts) c s
  | [], _, _, _, _ => rfl
  | t :: ts, u, c, s, h => by
    simp only [tagsOfL, List.mem_append] at h
    have h2 := fun c s => instL_low ρ dev τ τ' ts u c s (fun n hn => h n (.inr hn))
    simp only [lowL, instL, inst_low ρ dev τ τ' t u c s (fun n hn => h n (.inl hn)), h2]
end

/-! ## The attributes of a claimed element -/

/-- The names of a list of attributes. -/
abbrev keys {α : Type} (l : List (Str × α)) : List Str := l.map (·.1)

theorem upsert_nodup (l : List (Str × Val)) (a : Str × Val) (h : (keys l).Nodup) : (keys (upsert l a)).Nodup := by
  unfold upsert
  split
  · have : keys (l.map fun b => if b.1 = a.1 then a else b) = keys l := by
      simp only [keys, List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp]
      split <;> simp_all
    rw [this]; exact h
  · rename_i hn
    simp only [List.any_eq_true, not_exists, not_and, beq_iff_eq] at hn
    simp only [keys, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    simp only [List.mem_singleton] at hy
    exact hn b hb (by rw [e, hy])

theorem foldl_upsert_nodup : ∀ (es l : List (Str × Val)), (keys l).Nodup → (keys (es.foldl upsert l)).Nodup
  | [], _, h => h
  | a :: es, l, h => foldl_upsert_nodup es _ (upsert_nodup l a h)

/-- The attribute is applied to a property: `value` or `checked`. -/
def propKey (tag k : Str) : Prop := (hasValue tag ∧ k = valueKey) ∨ (tag = inputTag ∧ k = checkedKey)
instance (tag k : Str) : Decidable (propKey tag k) := inferInstanceAs (Decidable (_ ∨ _))

theorem applyOne_value (h dev : Bool) (tag : Str) (sp : Bool) (x : ElSt × List Warn) (a : Str × Val) :
    (applyOne h dev tag sp x a).1.value = if hasValue tag ∧ a.1 = valueKey then a.2.text else x.1.value := by
  unfold applyOne
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem valueKey_ne : valueKey ≠ checkedKey := by decide

theorem applyOne_checked (h dev : Bool) (tag : Str) (sp : Bool) (x : ElSt × List Warn) (a : Str × Val) :
    (applyOne h dev tag sp x a).1.checked = if tag = inputTag ∧ a.1 = checkedKey then a.2.truthy else x.1.checked := by
  unfold applyOne
  split
  · rename_i h1
    have : ¬(tag = inputTag ∧ a.1 = checkedKey) := fun h2 => valueKey_ne (h1.2.symm.trans h2.2)
    simp only [this, ite_false]
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem fold_value (h h' dev dev' : Bool) (tag : Str) (sp : Bool) : ∀ (es : List (Str × Val)) (x y : ElSt × List Warn),
    (hasValue tag ∧ valueKey ∈ keys es) ∨ x.1.value = y.1.value →
    (es.foldl (applyOne h dev tag sp) x).1.value = (es.foldl (applyOne h' dev' tag sp) y).1.value
  | [], x, y, H => by simpa using H
  | a :: es, x, y, H => by
    refine fold_value h h' dev dev' tag sp es _ _ ?_
    simp only [applyOne_value]
    by_cases hk : hasValue tag ∧ a.1 = valueKey
    · simp [hk]
    · simp only [hk, ite_false]
      rcases H with ⟨h1, h2⟩ | H
      · simp only [List.map_cons, List.mem_cons] at h2
        rcases h2 with h2 | h2
        · exact absurd ⟨h1, h2.symm⟩ hk
        · exact .inl ⟨h1, h2⟩
      · exact .inr H

theorem fold_checked (h h' dev dev' : Bool) (tag : Str) (sp : Bool) : ∀ (es : List (Str × Val)) (x y : ElSt × List Warn),
    (tag = inputTag ∧ checkedKey ∈ keys es) ∨ x.1.checked = y.1.checked →
    (es.foldl (applyOne h dev tag sp) x).1.checked = (es.foldl (applyOne h' dev' tag sp) y).1.checked
  | [], x, y, H => by simpa using H
  | a :: es, x, y, H => by
    refine fold_checked h h' dev dev' tag sp es _ _ ?_
    simp only [applyOne_checked]
    by_cases hk : tag = inputTag ∧ a.1 = checkedKey
    · simp [hk]
    · simp only [hk, ite_false]
      rcases H with ⟨h1, h2⟩ | H
      · simp only [List.map_cons, List.mem_cons] at h2
        rcases h2 with h2 | h2
        · exact absurd ⟨h1, h2.symm⟩ hk
        · exact .inl ⟨h1, h2⟩
      · exact .inr H

theorem setAttrIn_same {A : List (Str × Str)} {k s : Str} (h : (k, s) ∈ A) (hu : ∀ w, (k, w) ∈ A → w = s) :
    setAttrIn A k s = A := by
  have h1 : (A.any fun a => a.1 == k) = true := List.any_eq_true.mpr ⟨_, h, by simp⟩
  rw [setAttrIn, ite_eq_left h1]
  conv => rhs; rw [← List.map_id A]
  refine List.map_congr_left fun a ha => ?_
  split
  · rename_i e
    subst e
    rw [← hu a.2 ha]; rfl
  · rfl

theorem removeAttr_same {A : List (Str × Str)} {k : Str} (h : k ∉ keys A) : removeAttr A k = A := by
  unfold removeAttr
  refine List.filter_eq_self.mpr fun a ha => ?_
  simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun e => h (List.mem_map.mpr ⟨a, ha, e⟩)

/-- Applying the attributes that an element already has changes none of them. -/
theorem fold_attrs_keep (h dev : Bool) (tag : Str) (sp : Bool) (A : List (Str × Str)) :
    ∀ (es : List (Str × Val)) (x : ElSt × List Warn), x.1.attrs = A →
      (∀ a ∈ es, propKey tag a.1 ∨ match attrVal sp a.1 a.2 with
        | some s => (a.1, s) ∈ A ∧ ∀ w, (a.1, w) ∈ A → w = s
        | none => a.1 ∉ keys A) →
      (es.foldl (applyOne h dev tag sp) x).1.attrs = A
  | [], x, hx, _ => hx
  | a :: es, x, hx, H => by
    refine fold_attrs_keep h dev tag sp A es _ ?_ fun b hb => H b (by simp [hb])
    have H := H a (by simp)
    unfold applyOne
    split
    · exact hx
    · rename_i h1
      split
      · exact hx
      · rename_i h2
        have H := H.resolve_left (by simp only [propKey, not_or]; exact ⟨h1, h2⟩)
        split
        · exact hx
        · split <;> rename_i e <;> rw [e] at H
          · show setAttrIn x.1.attrs _ _ = A
            rw [hx]; exact setAttrIn_same H.1 H.2
          · show removeAttr x.1.attrs _ = A
            rw [hx]; exact removeAttr_same H

/-- The attribute that a new element gets. -/
def attrOf (tag : Str) (sp : Bool) (a : Str × Val) : Option (Str × Str) :=
  if propKey tag a.1 then none else (attrVal sp a.1 a.2).map (a.1, ·)

theorem mem_attrOf {tag : Str} {sp : Bool} {es : List (Str × Val)} {k : Str} (h : k ∈ keys (es.filterMap (attrOf tag sp))) :
    k ∈ keys es := by
  simp only [keys, List.mem_map, List.mem_filterMap] at h ⊢
  obtain ⟨b, ⟨a, ha, hb⟩, rfl⟩ := h
  refine ⟨a, ha, ?_⟩
  unfold attrOf at hb
  split at hb
  · cases hb
  · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hb; rfl

theorem fold_attrs_new (dev : Bool) (tag : Str) (sp : Bool) : ∀ (es pre : List (Str × Val)) (x : ElSt × List Warn),
    (keys (pre ++ es)).Nodup → x.1.attrs = pre.filterMap (attrOf tag sp) →
    (es.foldl (applyOne false dev tag sp) x).1.attrs = (pre ++ es).filterMap (attrOf tag sp)
  | [], pre, x, _, hx => by simpa using hx
  | a :: es, pre, x, hn, hx => by
    have e : pre ++ a :: es = (pre ++ [a]) ++ es := by simp
    rw [e] at hn ⊢
    refine fold_attrs_new dev tag sp es (pre ++ [a]) _ hn ?_
    have hk : a.1 ∉ keys (pre.filterMap (attrOf tag sp)) := by
      intro hm
      have hm := mem_attrOf hm
      simp only [keys, List.map_append, List.map_cons, List.map_nil, List.append_assoc] at hn
      rw [List.nodup_append] at hn
      exact hn.2.2 _ hm _ (by simp) rfl
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    unfold applyOne
    by_cases h1 : hasValue tag ∧ a.1 = valueKey
    · simp [h1, attrOf, propKey, hx]
    · by_cases h2 : tag = inputTag ∧ a.1 = checkedKey
      · rw [ite_eq_right h1, ite_eq_left h2]
        have : attrOf tag sp a = none := by rw [attrOf, ite_eq_left (.inr h2)]
        simp [this, hx]
      · have h3 : ¬propKey tag a.1 := by simp only [propKey, not_or]; exact ⟨h1, h2⟩
        rw [ite_eq_right h1, ite_eq_right h2]
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, attrOf, h3]
        cases attrVal sp a.1 a.2 with
        | none => simp only [Option.map_none, List.append_nil]; rw [hx]; exact removeAttr_same hk
        | some s =>
          simp only [Option.map_some, hx]
          have : ((pre.filterMap (attrOf tag sp)).any fun b => b.1 == a.1) = false := by
            simp only [List.any_eq_false, beq_iff_eq]
            exact fun b hb e => hk (List.mem_map.mpr ⟨b, hb, e⟩)
          show setAttrIn _ _ _ = _
          rw [setAttrIn, this]; rfl

theorem removeAttr_filterMap (es : List (Str × Val)) (g : Str × Val → Option Str) (k : Str) :
    removeAttr (es.filterMap fun a => (g a).map (a.1, ·)) k =
      es.filterMap fun a => if a.1 = k then none else (g a).map (a.1, ·) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [List.filterMap_cons]
    cases hg : g a with
    | none => simp only [Option.map_none, ite_self]; exact ih
    | some s =>
      by_cases hk : a.1 = k
      · simp only [Option.map_some, hk, ite_true, removeAttr, List.filter_cons]; simpa [removeAttr] using ih
      · simp only [Option.map_some, hk, ite_false, removeAttr, List.filter_cons]; simpa [removeAttr, hk] using ih

/-- The attributes of the server element, without those that are applied to a property. -/
theorem srv_attrs (tag : Str) (sp : Bool) (es : List (Str × Val)) :
    (if tag = inputTag then removeAttr (removeAttr (es.filterMap fun a => (attrVal sp a.1 a.2).map (a.1, ·)) valueKey) checkedKey
      else if tag = textareaTag then removeAttr (es.filterMap fun a => (attrVal sp a.1 a.2).map (a.1, ·)) valueKey
      else es.filterMap fun a => (attrVal sp a.1 a.2).map (a.1, ·)) = es.filterMap (attrOf tag sp) := by
  by_cases h1 : tag = inputTag
  · rw [ite_eq_left h1, removeAttr_filterMap]
    have := removeAttr_filterMap es (fun a => if a.1 = valueKey then none else attrVal sp a.1 a.2) checkedKey
    have e : (fun a : Str × Val => if a.1 = valueKey then none else (attrVal sp a.1 a.2).map (a.1, ·)) =
        fun a => (if a.1 = valueKey then none else attrVal sp a.1 a.2).map (a.1, ·) := by
      funext a; split <;> rfl
    rw [e, this]
    congr 1
    funext a
    by_cases hv : a.1 = valueKey <;> by_cases hc : a.1 = checkedKey <;> simp [attrOf, propKey, hasValue, h1, hv, hc]
  · rw [ite_eq_right h1]
    by_cases h2 : tag = textareaTag
    · rw [ite_eq_left h2, removeAttr_filterMap]
      congr 1
      funext a
      have h3 : textareaTag ≠ inputTag := by decide
      by_cases hv : a.1 = valueKey <;> simp [attrOf, propKey, hasValue, h2, h3, hv]
    · rw [ite_eq_right h2]
      congr 1
      funext a
      simp [attrOf, propKey, hasValue, h1, h2]

/-- **The attributes of a claimed `svelte:element`** (svelte-element.hydrate): when the server rendered the values
    that the client reads, an element that hydration claims has afterwards the attributes, in the same order, and
    the `value` and `checked` properties of an element that `mount` creates. For any attributes, tags and values,
    with the attributes that the server serializes and the properties set instead of attributes, and `src`, which
    keeps the server value. -/
theorem applyAll_same (dev dev' : Bool) (ρ : Env) (tag : Str) (as : List Attr) (hs : hasSpread as = true) :
    (applyAll true dev ρ tag as (srvEl ρ tag as)).1 = (applyAll false dev' ρ tag as {}).1 := by
  have he : entries true ρ as = entries false ρ as := by
    unfold entries
    have : ∀ h : Bool, (as.filter fun a => !(h && a.trusted as)) = as := by
      intro h
      refine List.filter_eq_self.mpr fun a _ => ?_
      cases a <;> simp [Attr.trusted, hs]
    rw [this, this]
  have hn : (keys (entries false ρ as)).Nodup := foldl_upsert_nodup _ [] (by simp)
  have hd : dropsDefaults tag as = decide (tag = inputTag) := by
    unfold dropsDefaults
    have : (as.any fun | .stat _ _ => false | .dyn k _ => k == valueKey || k == checkedKey | .spread _ => true) = true := by
      simp only [hasSpread, List.any_eq_true] at hs ⊢
      obtain ⟨a, ha, h⟩ := hs
      exact ⟨a, ha, by cases a <;> simp_all⟩
    exact (congrArg (decide (tag = inputTag) && ·) this).trans (Bool.and_true _)
  generalize hes : entries false ρ as = es at he hn
  -- the attributes that the server serialized
  let l := es.filterMap fun a => (attrVal true a.1 a.2).map (a.1, ·)
  have huniq : ∀ a ∈ es, ∀ b ∈ es, b.1 = a.1 → b = a := by
    intro a ha b hb e
    clear he hes l
    induction es with
    | nil => cases ha
    | cons c es ih =>
      rw [keys, List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hn.1 (List.mem_map.mpr ⟨b, hb', e⟩)).elim
      · exact (hn.1 (List.mem_map.mpr ⟨a, ha', e.symm⟩)).elim
      · exact ih hn.2 ha' hb'
  have hl : ∀ a ∈ es, match attrVal true a.1 a.2 with
      | some s => (a.1, s) ∈ l ∧ ∀ w, (a.1, w) ∈ l → w = s
      | none => a.1 ∉ keys l := by
    intro a ha
    have hu : ∀ w, (a.1, w) ∈ l → attrVal true a.1 a.2 = some w := by
      intro w hw
      obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hw
      obtain ⟨s, h1, h2⟩ := Option.map_eq_some_iff.mp e
      simp only [Prod.mk.injEq] at h2
      have : b = a := huniq a ha b hb h2.1
      subst this
      rw [h1, h2.2]
    split
    · rename_i s e
      exact ⟨List.mem_filterMap.mpr ⟨a, ha, by rw [e]; rfl⟩, fun w hw => by have := hu w hw; rw [e] at this; exact (Option.some.inj this).symm⟩
    · rename_i e
      intro hm
      obtain ⟨⟨k, w⟩, hb, rfl⟩ := List.mem_map.mp hm
      have := hu w hb
      rw [e] at this; cases this
  have hsv : srvEl ρ tag as = (if tag = inputTag then
        { attrs := l, value := (attrLookup valueKey l).getD [], checked := (attrLookup checkedKey l).isSome }
      else if tag = textareaTag then { attrs := removeAttr l valueKey, value := (attrLookup valueKey l).getD [] }
      else { attrs := l }) := by
    simp only [srvEl, hes, hs, l]
  have hmount := fold_attrs_new dev' tag true es [] ({}, []) (by simpa using hn) rfl
  simp only [List.nil_append] at hmount
  have hA := srv_attrs tag true es
  -- the properties: an attribute that sets one sets it on both sides, otherwise there is no such attribute
  have hnv : ∀ k, k ∉ keys es → attrLookup k l = none := by
    intro k hk
    refine attrLookup_none_of_not_mem fun hm => hk ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hb
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp e
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  have hval : (es.foldl (applyOne true dev tag true) (srvEl ρ tag as, [])).1.value =
      (es.foldl (applyOne false dev' tag true) ({}, [])).1.value := by
    refine fold_value _ _ _ _ _ _ _ _ _ ?_
    by_cases hm : hasValue tag ∧ valueKey ∈ keys es
    · exact .inl hm
    · refine .inr ?_
      show (srvEl ρ tag as).value = []
      rw [hsv]
      by_cases h1 : tag = inputTag
      · rw [ite_eq_left h1]; simp [hnv valueKey (fun h => hm ⟨.inl h1, h⟩)]
      · rw [ite_eq_right h1]
        by_cases h2 : tag = textareaTag
        · rw [ite_eq_left h2]; simp [hnv valueKey (fun h => hm ⟨.inr h2, h⟩)]
        · rw [ite_eq_right h2]
  have hchk : (es.foldl (applyOne true dev tag true) (srvEl ρ tag as, [])).1.checked =
      (es.foldl (applyOne false dev' tag true) ({}, [])).1.checked := by
    refine fold_checked _ _ _ _ _ _ _ _ _ ?_
    by_cases hm : tag = inputTag ∧ checkedKey ∈ keys es
    · exact .inl hm
    · refine .inr ?_
      show (srvEl ρ tag as).checked = false
      rw [hsv]
      by_cases h1 : tag = inputTag
      · rw [ite_eq_left h1]; simp [hnv checkedKey (fun h => hm ⟨h1, h⟩)]
      · rw [ite_eq_right h1]; split <;> rfl
  -- the attributes of the claimed element
  have hatt : (es.foldl (applyOne true dev tag true) (srvEl ρ tag as, [])).1.attrs = (srvEl ρ tag as).attrs := by
    refine fold_attrs_keep true dev tag true _ es _ rfl fun a ha => ?_
    by_cases hp : propKey tag a.1
    · exact .inl hp
    · refine .inr ?_
      have h0 := hl a ha
      rw [hsv]
      by_cases h1 : tag = inputTag
      · rw [ite_eq_left h1]; exact h0
      · rw [ite_eq_right h1]
        by_cases h2 : tag = textareaTag
        · rw [ite_eq_left h2]
          have hne : a.1 ≠ valueKey := fun e => hp (.inl ⟨.inr h2, e⟩)
          have hsub : ∀ w, (a.1, w) ∈ removeAttr l valueKey ↔ (a.1, w) ∈ l := by
            intro w; simp [removeAttr, hne]
          split <;> rename_i e <;> rw [e] at h0
          · exact ⟨(hsub _).mpr h0.1, fun w hw => h0.2 w ((hsub w).mp hw)⟩
          · intro hm
            obtain ⟨⟨k, w⟩, hb, rfl⟩ := List.mem_map.mp hm
            exact h0 (List.mem_map.mpr ⟨_, (hsub w).mp hb, rfl⟩)
        · rw [ite_eq_right h2]; exact h0
  have hr : (applyAll false dev' ρ tag as {}).1 = (es.foldl (applyOne false dev' tag true) ({}, [])).1 := by
    simp only [applyAll, hes, hs, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [hr]
  simp only [applyAll, he, hs, hd, Bool.true_and, decide_eq_true_eq]
  generalize es.foldl (applyOne false dev' tag true) ({}, []) = y at hmount hval hchk
  generalize es.foldl (applyOne true dev tag true) (srvEl ρ tag as, []) = x at hval hchk hatt
  rw [hsv] at hatt
  by_cases h1 : tag = inputTag
  · rw [ite_eq_left h1] at hatt hA ⊢
    show ({ x.1 with attrs := removeAttr (removeAttr x.1.attrs valueKey) checkedKey } : ElSt) = y.1
    rw [hatt]
    have : removeAttr (removeAttr l valueKey) checkedKey = y.1.attrs := hA.trans hmount.symm
    rw [this]
    cases hx : x.1; cases hy : y.1
    rw [hx, hy] at hval hchk
    simp only at hval hchk
    rw [hval, hchk]
  · rw [ite_eq_right h1] at hatt hA ⊢
    have h3 : x.1.attrs = y.1.attrs := by
      rw [hatt]
      by_cases h2 : tag = textareaTag
      · rw [ite_eq_left h2] at hA ⊢; exact hA.trans hmount.symm
      · rw [ite_eq_right h2] at hA ⊢; exact hA.trans hmount.symm
    cases hx : x.1; cases hy : y.1
    rw [hx, hy] at h3 hval hchk
    simp only at h3 hval hchk
    rw [h3, hval, hchk]

/-! ## The DOM -/

/-- A DOM node without its identity. -/
inductive Sh where
  | text (d : Str)
  | el (tag : Str) (st : ElSt) (kids : List Sh)

mutual
/-- The DOM nodes of an instance, without the markers; `f` says what is kept of the state of an element. -/
def sh (f : ElSt → ElSt) : IT → List Sh
  | .text _ d _ => [.text d]
  | .el _ tag st _ _ kids => [.el tag (f st) (shL f kids)]
  | .html _ _ => []
  | .ifb _ kids => shL f kids
  | .comp _ _ _ kids => shL f kids
/-- `sh` of each instance. -/
def shL (f : ElSt → ElSt) : List IT → List Sh
  | [] => []
  | t :: ts => sh f t ++ shL f ts
end

mutual
/-- The templates that `low` gives: no HTML tag and no `$props.id()`, and no attributes or a spread attribute. -/
def okT : Tm → Bool
  | .text _ => true
  | .el _ as _ kids => (as.isEmpty || hasSpread as) && okL kids
  | .html _ => false
  | .ifb _ a b => okL a && okL b
  | .comp _ id _ body => !id && okL body
/-- `okT` of each node. -/
def okL : List Tm → Bool
  | [] => true
  | t :: ts => okT t && okL ts
end

mutual
/-- The DOM nodes that a template has with the values `ρ`. -/
def tsh (ρ : Env) (f : ElSt → ElSt) : Tm → List Sh
  | .text ps => [.text (textOf ρ (ps.map (Ex.res none)))]
  | .el tag as _ kids => [.el tag (f (applyAll false false ρ tag (as.map (Attr.res none)) {}).1) (tshL ρ f kids)]
  | .html _ => []
  | .ifb n a b => if (ρ.val n).truthy then tshL ρ f a else tshL ρ f b
  | .comp _ _ _ body => tshL ρ f body
/-- `tsh` of each node. -/
def tshL (ρ : Env) (f : ElSt → ElSt) : List Tm → List Sh
  | [] => []
  | t :: ts => tsh ρ f t ++ tshL ρ f ts
end

theorem applyOne_dev (dev dev' : Bool) (tag : Str) (sp : Bool) (x y : ElSt × List Warn) (h : x.1 = y.1) (a : Str × Val) :
    (applyOne false dev tag sp x a).1 = (applyOne false dev' tag sp y a).1 := by
  unfold applyOne
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, h]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem applyAll_dev (dev : Bool) (ρ : Env) (tag : Str) (as : List Attr) (st : ElSt) :
    (applyAll false dev ρ tag as st).1 = (applyAll false false ρ tag as st).1 := by
  simp only [applyAll, Bool.false_and, Bool.false_eq_true, ite_false]
  generalize entries false ρ as = es
  have : ∀ (es : List (Str × Val)) (x y : ElSt × List Warn), x.1 = y.1 →
      (es.foldl (applyOne false dev tag (hasSpread as)) x).1 = (es.foldl (applyOne false false tag (hasSpread as)) y).1 := by
    intro es
    induction es with
    | nil => exact fun x y h => h
    | cons a es ih => exact fun x y h => ih _ _ (applyOne_dev _ _ _ _ _ _ h a)
  exact this es _ _ rfl

theorem hasSpread_res (as : List Attr) : hasSpread (as.map (Attr.res none)) = hasSpread as := by
  simp only [hasSpread, List.any_map]
  congr 1
  funext a; cases a <;> rfl

mutual
/-- What `mount` creates. -/
theorem inst_new (ρ : Env) (dev : Bool) (f : ElSt → ElSt) : ∀ (t : Tm) (s s' : S) (it : IT) (c : Cur), okT t = true →
    inst ρ dev none t none s = (s', some (it, c)) → sh f it = tsh ρ f t ∧ c = none
  | .text ps, s, s', it, c, _, h => by simp only [inst] at h; cases h; exact ⟨rfl, rfl⟩
  | .el tag as use kids, s, s', it, c, hk, h => by
    simp only [okT, Bool.and_eq_true] at hk
    simp only [inst] at h
    obtain ⟨s1, a, h1, h2⟩ := bindR_some h
    cases h2
    refine ⟨?_, rfl⟩
    simp only [sh, tsh, (instL_new ρ dev f kids _ _ a.1 a.2 hk.2 h1).1, applyAll_dev]
  | .html e, _, _, _, _, hk, _ => by simp [okT] at hk
  | .ifb n a b, s, s', it, c, hk, h => by
    simp only [okT, Bool.and_eq_true] at hk
    simp only [inst] at h
    obtain ⟨s1, r, h1, h2⟩ := bindR_some h
    cases h2
    cases hc : (ρ.val n).truthy <;> simp only [hc, Bool.false_eq_true, ite_false, ite_true] at h1
    · exact ⟨by simp only [sh, tsh, hc]; exact (instL_new ρ dev f b _ _ r.1 r.2 hk.2 h1).1, rfl⟩
    · exact ⟨by simp only [sh, tsh, hc]; exact (instL_new ρ dev f a _ _ r.1 r.2 hk.1 h1).1, rfl⟩
  | .comp name id effs body, s, s', it, c, hk, h => by
    simp only [okT, Bool.and_eq_true, Bool.not_eq_true'] at hk
    obtain ⟨hid, hk⟩ := hk
    subst hid
    simp only [inst, openComp, Bool.false_eq_true, ite_false] at h
    obtain ⟨s1, a, h1, h2⟩ := bindR_some h
    obtain ⟨e1, e2⟩ := instL_new ρ dev f body _ _ a.1 a.2 hk h1
    rw [e2] at h2
    simp only [closeBlock, Option.map_some] at h2
    cases h2
    exact ⟨by simp only [sh, tsh, e1], rfl⟩
theorem instL_new (ρ : Env) (dev : Bool) (f : ElSt → ElSt) : ∀ (ts : List Tm) (s s' : S) (its : List IT) (c : Cur),
    okL ts = true → instL ρ dev none ts none s = (s', some (its, c)) → shL f its = tshL ρ f ts ∧ c = none
  | [], s, s', its, c, _, h => by simp only [instL] at h; cases h; exact ⟨rfl, rfl⟩
  | t :: ts, s, s', its, c, hk, h => by
    simp only [okL, Bool.and_eq_true] at hk
    simp only [instL] at h
    obtain ⟨s1, a, h1, h⟩ := bindR_some h
    obtain ⟨s2, b, h2, h⟩ := bindR_some h
    obtain ⟨e1, e2⟩ := inst_new ρ dev f t _ _ a.1 a.2 hk.1 h1
    rw [e2] at h2
    obtain ⟨e3, e4⟩ := instL_new ρ dev f ts _ _ b.1 b.2 hk.2 h2
    cases h
    exact ⟨by simp only [shL, tshL, e1, e3], e4⟩
end

theorem applyAll_nil (h dev : Bool) (ρ σ : Env) (tag : Str) :
    (applyAll h dev ρ tag [] (srvEl σ tag [])).1 = {} ∧ (applyAll false false ρ tag [] {}).1 = {} := by
  constructor
  · simp only [applyAll, entries, dropsDefaults, List.filter_nil, List.flatMap_nil, List.foldl_nil, List.any_nil,
      Bool.and_false, Bool.false_eq_true, ite_false, srvEl, List.filterMap_nil]
    split
    · rfl
    · split <;> rfl
  · rfl

/-- What `f` keeps of the state of an element is the same for a claimed and a created element. -/
def Keeps (f : ElSt → ElSt) (σ ρ : Env) (dev : Bool) : Prop := ∀ tag as, hasSpread as = true →
  f (applyAll true dev ρ tag as (srvEl σ tag as)).1 = f (applyAll false false ρ tag as {}).1

mutual
/-- What `hydrate` gives over the output of the server: the nodes of the template, as `mount` creates them. -/
theorem inst_claim (ρ σ : Env) (sdev cdev : Bool) (pre : Str) (f : ElSt → ElSt) (hf : Keeps f σ ρ cdev) :
    ∀ (t : Tm) (s0 s s' : S) (rest : List DN) (it : IT) (c : Cur), okT t = true → t.wf = true →
      (t.isText = true → headText rest = false) →
      inst ρ cdev none t (some (ser sdev (srv σ pre none t s0).2 ++ rest)) s = (s', some (it, c)) → sh f it = tsh ρ f t
  | .text ps, s0, s, s', rest, it, c, _, _, _, h => by
    simp only [inst] at h
    split at h <;> cases h <;> rfl
  | .el tag as use kids, s0, s, s', rest, it, c, hk, hw, _, h => by
    simp only [okT, Bool.and_eq_true] at hk
    simp only [Tm.wf] at hw
    simp only [srv, ser, List.cons_append, List.nil_append, inst] at h
    obtain ⟨s1, a, h1, h⟩ := bindR_some h
    have e := instL_claim ρ σ sdev cdev pre f hf kids _ _ s1 [] a.1 a.2 hk.2 hw rfl (by simpa using h1)
    split at h
    · cases h
      simp only [sh, tsh, e]
      have hst : f (applyAll true cdev ρ tag (as.map (Attr.res none)) (srvEl σ tag (as.map (Attr.res none)))).1 =
          f (applyAll false false ρ tag (as.map (Attr.res none)) {}).1 := by
        rcases Bool.or_eq_true _ _ ▸ hk.1 with h | h
        · have : as = [] := by simpa using h
          subst this
          rw [List.map_nil, (applyAll_nil true cdev ρ σ tag).1, (applyAll_nil true cdev ρ σ tag).2]
        · exact hf tag _ (by rw [hasSpread_res]; exact h)
      rw [hst]
    · cases h
  | .html e, _, _, _, _, _, _, hk, _, _, _ => by simp [okT] at hk
  | .ifb n a b, s0, s, s', rest, it, c, hk, hw, _, h => by
    simp only [okT, Bool.and_eq_true] at hk
    simp only [Tm.wf, Bool.and_eq_true] at hw
    simp only [srv, ser, List.cons_append, List.append_assoc, inst] at h
    cases hs : (σ.val n).truthy <;> cases hc : (ρ.val n).truthy <;>
      simp only [hs, hc, Bool.false_eq_true, ite_false, ite_true, List.nil_append, Bool.true_eq_false] at h
    · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
      have e := instL_claim ρ σ sdev cdev pre f hf b _ _ s1 _ r.1 r.2 hk.2 hw.2 rfl h1
      simp only [Prod.mk.injEq, Option.map_eq_some_iff] at h2
      obtain ⟨-, _, -, h2, -⟩ := h2
      subst h2; simp only [sh, tsh, hc, e, Bool.false_eq_true, ite_false]
    · split at h
      · cases h
      · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
        have e := instL_new ρ cdev f a _ s1 r.1 r.2 hk.1 h1
        cases h2; simp only [sh, tsh, hc, e.1, ite_true]
    · split at h
      · cases h
      · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
        have e := instL_new ρ cdev f b _ s1 r.1 r.2 hk.2 h1
        cases h2; simp only [sh, tsh, hc, e.1, Bool.false_eq_true, ite_false]
    · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
      have e := instL_claim ρ σ sdev cdev pre f hf a _ _ s1 _ r.1 r.2 hk.1 hw.1 rfl h1
      simp only [Prod.mk.injEq, Option.map_eq_some_iff] at h2
      obtain ⟨-, _, -, h2, -⟩ := h2
      subst h2; simp only [sh, tsh, hc, e, ite_true]
  | .comp name id effs body, s0, s, s', rest, it, c, hk, hw, _, h => by
    simp only [okT, Bool.and_eq_true, Bool.not_eq_true'] at hk
    obtain ⟨hid, hk⟩ := hk
    subst hid
    simp only [Tm.wf] at hw
    simp only [srv, ser, inst, openComp, Bool.false_eq_true, ite_false, List.cons_append, List.append_assoc,
      List.nil_append] at h
    obtain ⟨s1, a, h1, h2⟩ := bindR_some h
    have e := instL_claim ρ σ sdev cdev pre f hf body _ _ s1 _ a.1 a.2 hk hw rfl h1
    simp only [Prod.mk.injEq, Option.map_eq_some_iff] at h2
    obtain ⟨-, _, -, h2, -⟩ := h2
    subst h2; simp only [sh, tsh, e]
theorem instL_claim (ρ σ : Env) (sdev cdev : Bool) (pre : Str) (f : ElSt → ElSt) (hf : Keeps f σ ρ cdev) :
    ∀ (ts : List Tm) (s0 s s' : S) (rest : List DN) (its : List IT) (c : Cur), okL ts = true → wfL ts = true →
      headText rest = false →
      instL ρ cdev none ts (some (serL sdev (srvL σ pre none ts s0).2 ++ rest)) s = (s', some (its, c)) →
        shL f its = tshL ρ f ts
  | [], s0, s, s', rest, its, c, _, _, _, h => by simp only [instL] at h; cases h; rfl
  | t :: ts, s0, s, s', rest, its, c, hk, hw, hr, h => by
    simp only [okL, Bool.and_eq_true] at hk
    have hw' := hw
    simp only [wfL, Bool.and_eq_true] at hw
    have ht : t.isText = true → headText (serL sdev (srvL σ pre none ts (srv σ pre none t s0).1).2 ++ rest) = false :=
      fun ht => serL_head sdev pre none ts (by simpa [ht] using hw.1.2) _ hr
    obtain ⟨s2, i2, w, h3, -, -⟩ := inst_srv ρ σ sdev cdev pre t none s0 s
      (serL sdev (srvL σ pre none ts (srv σ pre none t s0).1).2 ++ rest) hw.1.1 ht
    simp only [srvL, serL, List.append_assoc, instL, h3, bindR] at h
    obtain ⟨s3, b, h4, h⟩ := bindR_some (x := instL ρ cdev none ts _ s2) (f := fun b s2 => (s2, some (i2 :: b.1, b.2))) h
    have e1 := inst_claim ρ σ sdev cdev pre f hf t s0 s s2 _ i2 _ hk.1 hw.1.1 ht h3
    have e2 := instL_claim ρ σ sdev cdev pre f hf ts _ s2 s3 rest b.1 b.2 hk.2 hw.2 hr h4
    cases h
    simp only [shL, tshL, e1, e2]
end

/-! ## The callbacks of the directives -/

/-- The kind of a directive. -/
def Dir.kind : Dir → CbK
  | .action _ => .action
  | _ => .attachment

mutual
/-- The callbacks that the template at the path `p` has with the values `ρ`: for each `svelte:element` with a truthy
    tag that is shown those of its directives, in source order, before those of its content. The element of a
    `svelte:element` at the path `p` is at `p ++ [0, 0]`. -/
def dcbs (ρ : Env) (p : List Nat) : DTm → List (List Nat × CbK × Str)
  | .text _ => []
  | .el _ kids => dcbsL ρ p 0 kids
  | .dyn n _ ds kids => if (ρ.val n).truthy then
      (ds.map fun d => (p ++ [0, 0], d.kind, d.use.2)) ++ (if isVoid (tagIn ρ n) then [] else dcbsL ρ (p ++ [0, 0]) 0 kids)
    else []
  | .ifb n a b => if (ρ.val n).truthy then dcbsL ρ (p ++ [0]) 0 a else dcbsL ρ (p ++ [1]) 0 b
  | .comp _ effs body => dcbsL ρ p 0 body ++ effs.map fun x => (p, if x.1 then .onMount else .effect, x.2)
/-- `dcbs` of each node, the first at position `n`. -/
def dcbsL (ρ : Env) (p : List Nat) (n : Nat) : List DTm → List (List Nat × CbK × Str)
  | [] => []
  | t :: ts => dcbs ρ (p ++ [n]) t ++ dcbsL ρ p (n + 1) ts
end

mutual
/-- `dcbs` for the templates that `low` gives. -/
def tcD (ρ : Env) (p : List Nat) : Tm → List (List Nat × CbK × Str)
  | .text _ => []
  | .el _ _ use kids => (use.map fun x => (p, if x.1 then CbK.attachment else CbK.action, x.2)) ++ tcDL ρ p 0 kids
  | .html _ => []
  | .ifb n a b => if (ρ.val n).truthy then tcDL ρ (p ++ [0]) 0 a else tcDL ρ (p ++ [1]) 0 b
  | .comp _ _ effs body => tcDL ρ p 0 body ++ effs.map fun x => (p, if x.1 then .onMount else .effect, x.2)
/-- `tcD` of each node, the first at position `n`. -/
def tcDL (ρ : Env) (p : List Nat) (n : Nat) : List Tm → List (List Nat × CbK × Str)
  | [] => []
  | t :: ts => tcD ρ (p ++ [n]) t ++ tcDL ρ p (n + 1) ts
end

mutual
theorem cbs_low (ρ : Env) : ∀ (t : DTm) (p : List Nat), tcD (env0 ρ) p (low (tagIn ρ) t) = dcbs ρ p t
  | .text _, _ => rfl
  | .el tag kids, p => by simp only [low, tcD, dcbs, cbsL_low ρ kids, List.map_nil, List.nil_append]
  | .dyn n as ds kids, p => by
    simp only [low, tcD, dcbs, tcDL, List.append_nil, List.map_map, List.append_assoc, List.singleton_append]
    show (if (ρ.val n).truthy then _ else _) = _
    have e : ∀ q : List Nat, ((fun x : Bool × Str => (q, if x.1 then CbK.attachment else CbK.action, x.2)) ∘ Dir.use) =
        fun d => (q, d.kind, d.use.2) := by intro q; funext d; cases d <;> rfl
    split
    · rw [e]
      split
      · rfl
      · rw [cbsL_low ρ kids]
    · rfl
  | .ifb n a b, p => by
    simp only [low, tcD, dcbs, cbsL_low ρ a, cbsL_low ρ b]; rfl
  | .comp name effs body, p => by simp only [low, tcD, dcbs, cbsL_low ρ body]
theorem cbsL_low (ρ : Env) : ∀ (ts : List DTm) (p : List Nat) (n : Nat),
    tcDL (env0 ρ) p n (lowL (tagIn ρ) ts) = dcbsL ρ p n ts
  | [], _, _ => rfl
  | t :: ts, p, n => by simp only [lowL, tcDL, dcbsL, cbs_low ρ t, cbsL_low ρ ts]
end

mutual
/-- The flush runs exactly the callbacks of the queue. -/
theorem cbsD_perm : ∀ (t : IT) (p : List Nat), (cbsD p t).Perm (t.cbs p)
  | .text _ _ _, _ => .refl _
  | .html _ _, _ => .refl _
  | .el _ _ _ _ _ kids, p => List.perm_append_comm.trans ((cbsDL_perm kids p 0).append_right _)
  | .ifb _ kids, _ => cbsDL_perm kids _ 0
  | .comp _ _ _ kids, p => (cbsDL_perm kids p 0).append_right _
theorem cbsDL_perm : ∀ (ts : List IT) (p : List Nat) (n : Nat), (cbsDL p n ts).Perm (cbsL p n ts)
  | [], _, _ => .refl _
  | t :: ts, p, n => (cbsD_perm t _).append (cbsDL_perm ts p (n + 1))
end

theorem effCbs_strip (p : List Nat) (effs : List (Bool × Str)) : ((effCbs effs).map (p, ·)).map stripCb =
    effs.map fun x => (p, if x.1 then CbK.onMount else CbK.effect, x.2) := by
  simp [effCbs, stripCb, Function.comp_def]

mutual
/-- The callbacks of an instance are those of its template, whether its nodes are created or claimed. -/
theorem inst_tcD (ρ : Env) (dev : Bool) : ∀ (t : Tm) (u : Option Str) (c : Cur) (s s' : S) (it : IT) (c' : Cur)
    (p : List Nat), inst ρ dev u t c s = (s', some (it, c')) → (cbsD p it).map stripCb = tcD ρ p t
  | .text ps, u, c, s, s', it, c', p, h => by
    simp only [inst] at h
    split at h <;> cases h <;> rfl
  | .el tag as use kids, u, c, s, s', it, c', p, h => by
    simp only [inst] at h
    split at h
    · obtain ⟨s1, a, h1, h2⟩ := bindR_some h
      cases h2
      simp only [cbsD, tcD, List.map_append, useCbs_strip, instL_tcD ρ dev kids u _ _ _ a.1 a.2 p 0 h1]
    · obtain ⟨s1, a, h1, h2⟩ := bindR_some h
      split at h2
      · cases h2
        simp only [cbsD, tcD, List.map_append, useCbs_strip, instL_tcD ρ dev kids u _ _ _ a.1 a.2 p 0 h1]
      · cases h2
    · cases h
  | .html e, u, c, s, s', it, c', p, h => by
    simp only [inst] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl
  | .ifb n a b, u, c, s, s', it, c', p, h => by
    simp only [inst] at h
    have key : ∀ c0 s0 s1 (r : List IT × Cur), (if (ρ.val n).truthy = true then instL ρ dev u a c0 s0 else instL ρ dev u b c0 s0) =
        (s1, some r) → (cbsD p (.ifb (ρ.val n).truthy r.1)).map stripCb = tcD ρ p (.ifb n a b) := by
      intro c0 s0 s1 r hr
      cases hc : (ρ.val n).truthy <;> simp only [hc, Bool.false_eq_true, ite_false, ite_true] at hr
      · simp only [cbsD, tcD, hc, branchIx, Bool.false_eq_true, ite_false]
        exact instL_tcD ρ dev b u _ _ _ r.1 r.2 _ 0 hr
      · simp only [cbsD, tcD, hc, branchIx, ite_true]
        exact instL_tcD ρ dev a u _ _ _ r.1 r.2 _ 0 hr
    split at h
    · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
      cases h2; exact key _ _ _ r h1
    · split at h
      · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
        simp only [Prod.mk.injEq, Option.map_eq_some_iff] at h2
        obtain ⟨-, _, -, h2, -⟩ := h2
        subst h2; exact key _ _ _ r h1
      · split at h
        · cases h
        · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
          cases h2; exact key _ _ _ r h1
    · cases h
  | .comp name id effs body, u, c, s, s', it, c', p, h => by
    simp only [inst] at h
    split at h
    · cases h
    · obtain ⟨s1, a, h1, h2⟩ := bindR_some h
      simp only [Prod.mk.injEq, Option.map_eq_some_iff] at h2
      obtain ⟨-, _, -, h2, -⟩ := h2
      subst h2
      simp only [cbsD, tcD, List.map_append, effCbs_strip, instL_tcD ρ dev body _ _ _ _ a.1 a.2 p 0 h1]
theorem instL_tcD (ρ : Env) (dev : Bool) : ∀ (ts : List Tm) (u : Option Str) (c : Cur) (s s' : S) (its : List IT) (c' : Cur)
    (p : List Nat) (n : Nat), instL ρ dev u ts c s = (s', some (its, c')) → (cbsDL p n its).map stripCb = tcDL ρ p n ts
  | [], u, c, s, s', its, c', p, n, h => by simp only [instL] at h; cases h; rfl
  | t :: ts, u, c, s, s', its, c', p, n, h => by
    simp only [instL] at h
    obtain ⟨s1, a, h1, h⟩ := bindR_some h
    obtain ⟨s2, b, h2, h⟩ := bindR_some h
    have e1 := inst_tcD ρ dev t u _ _ _ a.1 a.2 (p ++ [n]) h1
    have e2 := instL_tcD ρ dev ts u _ _ _ b.1 b.2 p (n + 1) h2
    cases h
    simp only [cbsDL, tcDL, List.map_append, e1, e2]
end

/-- The callbacks of a hydrated or mounted root: `hydrate` and `mount` run none of them, and the flush runs those of
    the queue, each once, in the order `L`, each with the element that has it. -/
def FlushRunsD (s : S) (x : App) (L : List (List Nat × Cb)) : Prop :=
  x.s.ran = s.ran ∧ (flushD x).s.ran = s.ran ++ L.map (·.2) ∧ (flushD x).s.queue = [] ∧ (L.map (·.2)).Perm x.s.queue ∧
    ∀ q cb, (q, cb) ∈ L → ∃ y, x.root.at_ q = some y ∧ Owns y cb

theorem flushRunsD_of {ρ : Env} {dev : Bool} {t : Tm} {c c' : Cur} {s s' : S} {it : IT} {x : App}
    (h : inst ρ dev none t c s = (s', some (it, c'))) (hq : s.queue = []) (h1 : x.root = it) (h2 : x.s = s') :
    FlushRunsD s x (cbsD [] it) ∧ (cbsD [] it).map stripCb = tcD ρ [] t := by
  obtain ⟨a, b⟩ := inst_cbs ρ dev t none c s s' it c' h
  refine ⟨⟨by rw [h2, a], by simp only [flushD, h1, h2, a], rfl, ?_, fun q cb hm => ?_⟩,
    inst_tcD ρ dev t none c s s' it c' [] h⟩
  · rw [h2, (b []).1, hq, List.nil_append]; exact (cbsD_perm it []).map _
  · obtain ⟨r', y, e, h3, h4⟩ := cbs_at it [] q cb ((cbsD_perm it []).mem_iff.mp hm)
    simp only [List.nil_append] at e
    subst e
    exact ⟨y, by rw [h1]; exact h3, h4⟩

mutual
theorem ok_low (τ : Str → Str) : ∀ t : DTm, okT (low τ t) = true
  | .text _ => rfl
  | .el _ kids => by simp [low, okT, okL_low τ kids]
  | .dyn n as ds kids => by
    have h : hasSpread (dAs as) = true := by simp [hasSpread, dAs]
    simp only [low, okT, okL, h, Bool.or_true, Bool.true_and, Bool.and_true]
    split
    · rfl
    · exact okL_low τ kids
  | .ifb _ a b => by simp [low, okT, okL_low τ a, okL_low τ b]
  | .comp _ _ body => by simp [low, okT, okL_low τ body]
theorem okL_low (τ : Str → Str) : ∀ ts : List DTm, okL (lowL τ ts) = true
  | [] => rfl
  | t :: ts => by simp [lowL, okL, ok_low τ t, okL_low τ ts]
end

mutual
/-- A text sequence is maximal. -/
def DTm.wf : DTm → Bool
  | .text _ => true
  | .el _ kids => dwfL kids
  | .dyn _ _ _ kids => dwfL kids
  | .ifb _ a b => dwfL a && dwfL b
  | .comp _ _ body => dwfL body
/-- `DTm.wf` of each node, and no adjacent text sequences. -/
def dwfL : List DTm → Bool
  | [] => true
  | .text _ :: .text _ :: _ => false
  | t :: ts => t.wf && dwfL ts
end

theorem startsText_low (τ : Str → Str) (t : DTm) (ts : List DTm) : startsText (lowL τ (t :: ts)) = (low τ t).isText := rfl

mutual
theorem wf_low (τ : Str → Str) : ∀ t : DTm, t.wf = true → (low τ t).wf = true
  | .text _, _ => rfl
  | .el _ kids, h => by simp only [low, Tm.wf]; exact wfL_low τ kids h
  | .dyn n as ds kids, h => by
    simp only [low, Tm.wf, wfL, startsText, Tm.isText, Bool.and_false, Bool.not_false, Bool.and_true]
    split
    · rfl
    · exact wfL_low τ kids h
  | .ifb _ a b, h => by
    simp only [DTm.wf, Bool.and_eq_true] at h
    simp only [low, Tm.wf, wfL_low τ a h.1, wfL_low τ b h.2, Bool.and_true]
  | .comp _ _ body, h => by simp only [low, Tm.wf]; exact wfL_low τ body h
theorem wfL_low (τ : Str → Str) : ∀ ts : List DTm, dwfL ts = true → wfL (lowL τ ts) = true
  | [], _ => rfl
  | [t], h => by
    have h : t.wf = true := by cases t <;> simpa [dwfL] using h
    simp [lowL, wfL, wf_low τ t h, startsText]
  | t :: t' :: ts, h => by
    have h1 : t.wf = true ∧ dwfL (t' :: ts) = true ∧ ((low τ t).isText && (low τ t').isText) = false := by
      cases t <;> cases t' <;> simp_all [dwfL, low, Tm.isText, DTm.wf]
    have e := wfL_low τ (t' :: ts) h1.2.1
    have e2 : ((low τ t).isText && startsText (lowL τ (t' :: ts))) = false := h1.2.2
    rw [lowL, wfL, wf_low τ t h1.1, e2, e]; rfl
end

/-! ## The theorem -/

theorem refOf_append (a b : List Cb) (x : Str) : refOf (a ++ b) x =
    b.foldl (fun r c => if c.kind = .attachment ∧ c.name = 'b' :: x then c.node else r) (refOf a x) := by
  simp [refOf, List.foldl_append]

/-- A variable that one `bind:this` stores into holds the element of this one, whatever other callbacks run. -/
theorem refOf_unique (x : Str) (c : Cb) (hk : c.kind = .attachment) (hn : c.name = 'b' :: x) : ∀ l : List Cb, c ∈ l →
    (∀ d ∈ l, d.kind = .attachment → d.name = 'b' :: x → d = c) → refOf l x = c.node := by
  have key : ∀ (l : List Cb) (r : Option Nat), (∀ d ∈ l, d.kind = .attachment → d.name = 'b' :: x → d = c) →
      (c ∈ l ∨ r = c.node) →
      l.foldl (fun r c => if c.kind = .attachment ∧ c.name = 'b' :: x then c.node else r) r = c.node := by
    intro l
    induction l with
    | nil => intro r _ h; simpa using h
    | cons d l ih =>
      intro r hu h
      refine ih _ (fun e he => hu e (by simp [he])) ?_
      show c ∈ l ∨ (if d.kind = .attachment ∧ d.name = 'b' :: x then d.node else r) = c.node
      by_cases hd : d.kind = .attachment ∧ d.name = 'b' :: x
      · right; rw [ite_eq_left hd, hu d (by simp) hd.1 hd.2]
      · rw [ite_eq_right hd]
        rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd ⟨hk, hn⟩ hd
          · exact .inl h
        · exact .inr h
  exact fun l hc hu => key l none hu (.inl hc)

theorem render_low (σ ρ : Env) (pre : Str) (r : DRoot) (s : S) :
    renderD σ pre r s = render (env0 σ) pre (r.at_ fun n => if (σ.val n).truthy then tagIn σ n else tagIn ρ n) s := by
  simp only [renderD, render, Root.tm, DRoot.at_, srv]
  rw [srvL_low (env0 σ) pre (tagIn σ) (fun n => if (σ.val n).truthy then tagIn σ n else tagIn ρ n) r.body]
  intro n _ h
  have h : (σ.val n).truthy = true := h
  rw [h]; rfl

theorem inst_root (σ ρ : Env) (dev : Bool) (r : DRoot) (ha : Agree σ ρ r) (c : Cur) (s : S) :
    inst (env0 ρ) dev none (r.at_ (tagIn ρ)).tm c s =
      inst (env0 ρ) dev none (r.at_ fun n => if (σ.val n).truthy then tagIn σ n else tagIn ρ n).tm c s := by
  have h := fun u c s => instL_low (env0 ρ) dev (tagIn ρ)
    (fun n => if (σ.val n).truthy then tagIn σ n else tagIn ρ n) r.body u c s (by
      intro n hn ht
      have ht : (ρ.val n).truthy = true := ht
      cases hs : (σ.val n).truthy with
      | false => simp
      | true => simp [ha n hn hs ht])
  simp only [Root.tm, DRoot.at_, inst, h]

/-- **svelte-element.hydrate**. A component is rendered on the server with the values `σ`, and its output is in the
    target `D` (with any other nodes around it, and texts that the parser split). `hydrate` runs with the values `ρ`,
    which may differ from `σ` everywhere, except that the tags of a `svelte:element` are the same where both are
    truthy. Then, for the hydrated component `x` and a component `m` that `mount` creates with `ρ`:

    1. each element of the server at a place where the client has something is claimed: the client has there an
       element with the same identity (not a second one), the same tag, attributes and directives, and the state
       that applying the attributes of the client to it gives (hydrate.attribute.repair);
    2. the DOM has the same elements and texts, in the same tree, as that of `m`;
    3. if the values are the same, all attributes and the `value` and `checked` properties are the same too;
    4. nothing runs before the flush. The flush then runs the callbacks `L`: for each `svelte:element` that the client
       shows, each action, attachment and `bind:this`, in the order of `dcbs`, once; those of `m` are the same;
    5. each action, attachment and `bind:this` receives the element of its `svelte:element`, which is that of the
       server where the server rendered it, and the variable of a `bind:this` then holds it (when no other
       `bind:this` stores into the variable). -/
theorem hydrate_element (σ ρ : Env) (sdev cdev : Bool) (pre : Str) (r : DRoot) (s0 s t : S) (D : List DN)
    (hw : dwfL r.body = true) (ha : Agree σ ρ r) (hD : Holds sdev (renderD σ pre r s0).2 D) (hq : s.queue = [])
    (hr : s.ran = []) (htq : t.queue = []) :
    ∃ x m L M, hydrateD ρ cdev r D s = some x ∧ mountD ρ cdev r t = some m ∧
      (∀ p i tag st as use ks y, (renderD σ pre r s0).2.at_ p = some (.el i tag st as use ks) → x.root.at_ p = some y →
        ∃ ks', y = .el i tag (applyAll true cdev (env0 ρ) tag as st).1 as use ks') ∧
      sh (fun _ => {}) x.root = sh (fun _ => {}) m.root ∧
      (σ = ρ → sh id x.root = sh id m.root) ∧
      FlushRunsD s x L ∧ FlushRunsD t m M ∧ L.map stripCb = M.map stripCb ∧
      L.map stripCb = dcbs ρ [] (.comp r.name r.effs r.body) ∧
      ∀ q cb, (q, cb) ∈ L → cb.kind = .action ∨ cb.kind = .attachment →
        ∃ i tag st as use ks, x.root.at_ q = some (.el i tag st as use ks) ∧ cb.node = some i ∧
          (∀ y, (renderD σ pre r s0).2.at_ q = some y → ∃ st0 ks0, y = .el i tag st0 as use ks0) ∧
          ∀ v, cb.kind = .attachment → cb.name = 'b' :: v →
            (∀ c ∈ L.map (·.2), c.kind = .attachment → c.name = 'b' :: v → c = cb) →
            refOf (flushD x).s.ran v = some i := by
  let τ : Str → Str := fun n => if (σ.val n).truthy then tagIn σ n else tagIn ρ n
  have hwf : wfL (r.at_ τ).body = true := wfL_low τ r.body hw
  have hok : okT (r.at_ τ).tm = true := by simp [Root.tm, DRoot.at_, okT, okL_low]
  have hmnt : mountD ρ cdev r t = mount (env0 ρ) cdev (r.at_ τ) t := by
    simp only [mountD, mount, inst_root σ ρ cdev r ha, τ]
  have hhyd : hydrateD ρ cdev r D s = Pkg18SsrHydration05.hydrate (env0 ρ) cdev (r.at_ τ) D s := by
    simp only [hydrateD, Pkg18SsrHydration05.hydrate, inst_root σ ρ cdev r ha, τ]
  rw [render_low σ ρ pre r s0] at hD ⊢
  obtain ⟨x, w, h1, -, h8⟩ := hydrate_srv (env0 σ) (env0 ρ) sdev cdev pre (r.at_ τ) s0 s D hwf hD
  obtain ⟨s2, i2, h9, -⟩ := inst_fresh (env0 ρ) cdev (r.at_ τ).tm none t
  have h2 : mount (env0 ρ) cdev (r.at_ τ) t = some ⟨i2, s2, [], []⟩ := by simp only [mount, h9]
  obtain ⟨c1, c2, hi⟩ : ∃ c1 c2, inst (env0 ρ) cdev none (r.at_ τ).tm c1 s = (x.s, some (x.root, c2)) := by
    have h1 := h1
    simp only [Pkg18SsrHydration05.hydrate] at h1
    split at h1
    · cases h1
    · split at h1
      · rename_i hi; cases h1; exact ⟨_, _, hi⟩
      · cases h1
  -- the callbacks, and those of the template with the tags of the client
  obtain ⟨f1, g1⟩ := flushRunsD_of (x := x) hi hq rfl rfl
  obtain ⟨f2, g2⟩ := flushRunsD_of (x := ⟨i2, s2, [], []⟩) h9 htq rfl rfl
  have hcb : (cbsD [] x.root).map stripCb = dcbs ρ [] (.comp r.name r.effs r.body) := by
    have e := (flushRunsD_of (x := ⟨i2, s2, [], []⟩) ((inst_root σ ρ cdev r ha none t).trans h9) htq rfl rfl).2
    rw [g1, ← g2, e]
    simp only [Root.tm, DRoot.at_, tcD, dcbs, cbsL_low]
  -- the DOM
  have hdom : ∀ f, Keeps f (env0 σ) (env0 ρ) cdev → sh f x.root = sh f i2 := by
    intro f hf
    obtain ⟨before, after, hb, hs⟩ := hD
    obtain ⟨s', it, w', h, -, -⟩ := inst_srv (env0 ρ) (env0 σ) sdev cdev pre (r.at_ τ).tm none s0 s (.mk .closeR :: after)
      (by simpa [Root.tm, Tm.wf] using hwf) (fun h => by simp [Root.tm, Tm.isText] at h)
    have e : before ++ output sdev (render (env0 σ) pre (r.at_ τ) s0).2 ++ after =
        before ++ .mk .openR :: (ser sdev (srv (env0 σ) pre none (r.at_ τ).tm s0).2 ++ .mk .closeR :: after) := by
      simp [output, render]
    rw [e] at hs
    have hx : sh f it = sh f x.root := by
      rcases hs.start with ⟨h7, _⟩ | ⟨a1, a2, b1, b2, h7, h4, _, h5⟩
      · rw [Pkg18SsrHydration05.findStart_append hb] at h7; cases h7
      · rw [Pkg18SsrHydration05.findStart_append hb] at h7
        cases h7
        have hsp := inst_split (env0 ρ) cdev (r.at_ τ).tm none _ _ s (.claimed h5)
        rw [h] at hsp
        generalize hy : inst (env0 ρ) cdev none (r.at_ τ).tm (some b2) s = y at hsp
        cases hsp with
        | ok _ _ hc =>
          simp only [Pkg18SsrHydration05.hydrate, h4, hy] at h1
          split at h1
          · rename_i heq; cases heq; cases h1; rfl
          · cases h1
    rw [← hx, inst_claim (env0 ρ) (env0 σ) sdev cdev pre f hf _ s0 s s' _ it _ hok
      (by simpa [Root.tm, Tm.wf] using hwf) (fun h => by simp [Root.tm, Tm.isText] at h) h]
    exact (inst_new (env0 ρ) cdev f _ t s2 i2 none hok h9).1.symm
  refine ⟨x, _, _, _, hhyd.trans h1, hmnt.trans h2, ?_, hdom _ (fun _ _ _ => rfl), ?_, f1, f2, g1.trans g2.symm, hcb, ?_⟩
  · intro p i tag st as use ks y h9 h10
    obtain ⟨w', hh⟩ := h8.at_ (0 :: p) _ y h9 h10
    cases hh with
    | el _ _ _ _ _ k r0 => cases r0; exact ⟨_, rfl⟩
  · intro e
    subst e
    exact hdom id fun tag as hs => (applyAll_same cdev false (env0 σ) tag as hs)
  · intro q cb hm hk
    obtain ⟨i, tag, st, as, use, ks, a1, a2⟩ : ∃ i tag st as use ks, x.root.at_ q = some (.el i tag st as use ks) ∧
        cb.node = some i := by
      obtain ⟨y, hy, ho⟩ := f1.2.2.2.2 q cb hm
      cases y with
      | el i tag st as use ks =>
        simp only [Owns, useCbs, List.mem_map] at ho
        obtain ⟨_, _, rfl⟩ := ho
        exact ⟨i, tag, st, as, use, ks, hy, rfl⟩
      | comp n u es ks =>
        simp only [Owns, effCbs, List.mem_map] at ho
        obtain ⟨⟨b, _⟩, _, rfl⟩ := ho
        cases b <;> simp at hk
      | _ => exact ho.elim
    refine ⟨i, tag, st, as, use, ks, a1, a2, fun y0 h0 => ?_, fun v hk hn hu => ?_⟩
    · obtain ⟨w', hc⟩ := h8.at_ (0 :: q) y0 _ h0 a1
      cases hc with
      | el _ _ st0 _ _ k r0 => exact ⟨_, _, rfl⟩
    rw [f1.2.1, hr, List.nil_append, ← a2]
    exact refOf_unique v cb hk hn _ (List.mem_map.mpr ⟨_, hm, rfl⟩) hu

theorem inst_el (ρ : Env) (dev : Bool) (tag : Str) (as : List Attr) (use : List (Bool × Str)) (kids : List Tm) (c : Cur)
    (s s' : S) (its : List IT) (c' : Cur) (h : instL ρ dev none [.el tag as use kids] c s = (s', some (its, c'))) :
    ∃ i t st ks, its = [.el i t st (as.map (Attr.res none)) use ks] := by
  simp only [instL] at h
  obtain ⟨s1, a, h1, h⟩ := bindR_some h
  simp only [bindR] at h
  cases h
  simp only [inst] at h1
  split at h1
  · obtain ⟨s2, b, -, h1⟩ := bindR_some h1
    cases h1; exact ⟨_, _, _, _, rfl⟩
  · obtain ⟨s2, b, -, h1⟩ := bindR_some h1
    split at h1
    · cases h1; exact ⟨_, _, _, _, rfl⟩
    · cases h1
  · cases h1

/-- The client shows the element of a `svelte:element` with a truthy tag, whatever the cursor is. -/
theorem inst_shows (ρ : Env) (dev : Bool) (name : Str) (effs : List (Bool × Str)) (n tag : Str) (as : List Attr)
    (use : List (Bool × Str)) (kids : List Tm) (ht : (ρ.val n).truthy = true) (c : Cur) (s s' : S) (it : IT) (c' : Cur)
    (h : inst ρ dev none (.comp name false effs [.ifb n [.el tag as use kids] []]) c s = (s', some (it, c'))) :
    ∃ i t st ks, it.at_ [0, 0, 0] = some (.el i t st (as.map (Attr.res none)) use ks) := by
  simp only [inst] at h
  split at h
  · cases h
  · obtain ⟨s1, a, h1, h⟩ := bindR_some h
    simp only [Prod.mk.injEq, Option.map_eq_some_iff] at h
    obtain ⟨-, _, -, h, -⟩ := h
    subst h
    simp only [Bool.false_eq_true, ite_false, instL] at h1
    obtain ⟨s2, b, h2, h1⟩ := bindR_some h1
    simp only [bindR] at h1
    cases h1
    have key : ∃ its, b.1 = .ifb true its ∧ ∃ c s s' c', instL ρ dev none [.el tag as use kids] c s = (s', some (its, c')) := by
      simp only [inst, ht, ite_true] at h2
      split at h2
      · obtain ⟨s3, r, h3, h2⟩ := bindR_some h2
        cases h2; exact ⟨_, rfl, _, _, _, _, h3⟩
      · split at h2
        · obtain ⟨s3, r, h3, h2⟩ := bindR_some h2
          simp only [Prod.mk.injEq, Option.map_eq_some_iff] at h2
          obtain ⟨-, _, -, h2⟩ := h2
          rw [← h2]
          exact ⟨_, rfl, _, _, _, _, h3⟩
        · split at h2
          · cases h2
          · obtain ⟨s3, r, h3, h2⟩ := bindR_some h2
            cases h2; exact ⟨_, rfl, _, _, _, _, h3⟩
      · cases h2
    obtain ⟨its, e, c1, s3, s4, c2, h3⟩ := key
    obtain ⟨i, t, st, ks, e2⟩ := inst_el ρ dev tag as use kids c1 s3 s4 its c2 h3
    refine ⟨i, t, st, ks, ?_⟩
    simp only [e, e2, IT.at_, atL, branchIx, ite_true]

/-- **svelte-element.hydrate**, for one `svelte:element`: a component whose template is a `svelte:element` with any
    attributes, directives and content, and a tag that is truthy and the same on both sides. The server output has
    one element with this tag; hydration gives an instance with the same element, and the flush runs each directive
    of the `svelte:element` with this element. -/
theorem hydrate_one (σ ρ : Env) (sdev cdev : Bool) (pre : Str) (n : Str) (as : List Attr) (ds : List Dir)
    (kids : List DTm) (s0 s : S) (D : List DN) (hw : dwfL kids = true) (h1 : (σ.val n).truthy = true)
    (h2 : (ρ.val n).truthy = true) (h3 : tagIn σ n = tagIn ρ n)
    (hk : ∀ k ∈ tagsOfL kids, (σ.val k).truthy = true → (ρ.val k).truthy = true → tagIn σ k = tagIn ρ k)
    (hD : Holds sdev (renderD σ pre { body := [.dyn n as ds kids] } s0).2 D) (hq : s.queue = []) (hr : s.ran = []) :
    ∃ x st ks st' ks', hydrateD ρ cdev { body := [.dyn n as ds kids] } D s = some x ∧
      (renderD σ pre { body := [.dyn n as ds kids] } s0).2.at_ [0, 0, 0] =
        some (.el s0.nextN (tagIn ρ n) st ((dAs as).map (Attr.res none)) (ds.map Dir.use) ks) ∧
      x.root.at_ [0, 0, 0] =
        some (.el s0.nextN (tagIn ρ n) st' ((dAs as).map (Attr.res none)) (ds.map Dir.use) ks') ∧
      ∀ d ∈ ds, (⟨d.kind, d.use.2, some s0.nextN⟩ : Cb) ∈ (flushD x).s.ran := by
  have hw' : dwfL [.dyn n as ds kids] = true := by simpa [dwfL, DTm.wf] using hw
  have ha : Agree σ ρ { body := [.dyn n as ds kids] } := by
    intro k hk'
    simp only [tagsOfL, tagsOf, List.append_nil, List.mem_cons] at hk'
    rcases hk' with rfl | hk'
    · exact fun _ _ => h3
    · exact hk k hk'
  obtain ⟨x, m, L, M, e1, -, e2, -, -, e3, -, -, e4, e5⟩ :=
    hydrate_element σ ρ sdev cdev pre { body := [.dyn n as ds kids] } s0 s {} D hw' ha hD hq hr rfl
  have ht : ((env0 σ).val n).truthy = true := h1
  obtain ⟨st, ks, hs⟩ : ∃ st ks, (renderD σ pre { body := [.dyn n as ds kids] } s0).2.at_ [0, 0, 0] =
      some (.el s0.nextN (tagIn ρ n) st ((dAs as).map (Attr.res none)) (ds.map Dir.use) ks) := by
    refine ⟨srvEl (env0 σ) (tagIn ρ n) ((dAs as).map (Attr.res none)),
      (srvL (env0 σ) pre none (if isVoid (tagIn ρ n) then [] else lowL (tagIn σ) kids)
        { s0 with nextN := s0.nextN + 1, scripts := s0.scripts ++ [("root".toList, none)] }).2, ?_⟩
    simp only [renderD, render, Root.tm, DRoot.at_, lowL, low, srv, srvL, ht, ite_true, IT.at_, atL, branchIx, h3,
      Bool.false_eq_true, ite_false]
  obtain ⟨i, t, st', ks', hc⟩ : ∃ i t st ks, x.root.at_ [0, 0, 0] =
      some (.el i t st ((dAs as).map (Attr.res none)) (ds.map Dir.use) ks) := by
    have e1 := e1
    simp only [hydrateD, Pkg18SsrHydration05.hydrate] at e1
    split at e1
    · cases e1
    · split at e1
      · rename_i hi
        cases e1
        exact inst_shows (env0 ρ) cdev _ _ n _ _ _ _ h2 _ _ _ _ _ hi
      · cases e1
  obtain ⟨ks'', e6⟩ := e2 _ _ _ _ _ _ _ _ hs hc
  cases e6
  refine ⟨x, st, ks, _, ks', e1, hs, hc, fun d hd => ?_⟩
  have hm : (([0, 0, 0] : List Nat), d.kind, d.use.2) ∈ L.map stripCb := by
    rw [e4]
    simp only [dcbs, dcbsL, h2, ite_true, List.append_nil, List.nil_append, List.cons_append, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨d, hd, rfl⟩)
  obtain ⟨⟨q, cb⟩, hcb, e7⟩ := List.mem_map.mp hm
  simp only [stripCb, Prod.mk.injEq] at e7
  obtain ⟨rfl, e8, e9⟩ := e7
  obtain ⟨i, tag, st1, as1, use1, ks1, e10, e11, -⟩ := e5 _ _ hcb (by rw [e8]; cases d <;> simp [Dir.kind])
  rw [hc] at e10
  cases e10
  rw [e3.2.1, hr, List.nil_append]
  refine List.mem_map.mpr ⟨_, hcb, ?_⟩
  cases cb; simp only at e8 e9 e11; rw [e8, e9, e11]

end SvelteSSR.Pkg16SpecialElements10.Hyd
