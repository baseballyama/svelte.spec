/-
  Annex D.12 (SvelteElements), package "00-front-07": every group of rules of `check` gives the same
  errors for two contexts that differ in the `customElement` option and attribute only
  (`Pkg00Front07Attr.Same`).
-/
import SvelteElements.Pkg00Front07Attr

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic

/-! ## The root of a member chain, and the reassigned bindings -/

theorem memberRoot_congr (x x' : Ctx) (hs : x'.syn = x.syn) (e : Js) :
    x'.memberRoot e = x.memberRoot e := by
  rw [Ctx.memberRoot, Ctx.memberRoot, hs]
  split
  · rfl
  · split
    · exact memberRoot_congr x x' hs _
    · rfl
  · split
    · exact memberRoot_congr x x' hs _
    · rfl
  · split
    · exact memberRoot_congr x x' hs _
    · rfl
  · rfl
termination_by e.text.length

theorem bindTarget_congr (x x' : Ctx) (hs : x'.syn = x.syn) (d : Directive) :
    x'.bindTarget d = x.bindTarget d := by
  unfold Ctx.bindTarget
  simp only [memberRoot_congr x x' hs, hs]

theorem reassigned_congr (x x' : Ctx) (hs : x'.syn = x.syn) (hr : x'.refs = x.refs)
    (hv : x'.visits = x.visits) (bd : Binding) : x'.reassigned bd = x.reassigned bd := by
  unfold Ctx.reassigned Ctx.binds
  simp only [bindTarget_congr x x' hs, hr, hv]

namespace Same

variable {x : Ctx} {b : Bool} {os : List Element} (h : Same x b os)
include h

theorem storeDiags (n : String) : (change x b os).storeDiags n = x.storeDiags n := by
  unfold Ctx.storeDiags
  have h1 := h.runes
  have h2 : (change x b os).refs.filter (·.isStoreSub (change x b os).syn (change x b os).st
      (change x b os).opts (change x b os).c) = x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c) :=
    List.filter_congr fun r _ => h.storeSub r
  have hs : (change x b os).syn = x.syn := rfl
  rw [h2]
  simp only [hs, h1]
  rfl

theorem storeNames : (change x b os).storeNames = x.storeNames := by
  unfold Ctx.storeNames
  have h2 : (change x b os).refs.filter (·.isStoreSub (change x b os).syn (change x b os).st
      (change x b os).opts (change x b os).c) = x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c) :=
    List.filter_congr fun r _ => h.storeSub r
  rw [h2]

theorem checkStores : (change x b os).checkStores = x.checkStores := by
  unfold Ctx.checkStores
  rw [h.storeNames]
  congr 1
  funext n
  exact h.storeDiags n

theorem checkDollarSnippets : (change x b os).checkDollarSnippets = x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets
  have hst : (change x b os).st = x.st := rfl
  have hs : (change x b os).syn = x.syn := rfl
  simp only [h.storeNames, h.storeDiags, hs, hst, h.storeSub]
  rfl

theorem checkMode : (change x b os).checkMode = x.checkMode := by
  have hm := h.unmarked
  have hst : (change x b os).st = x.st := rfl
  have hs : (change x b os).syn = x.syn := rfl
  unfold Ctx.checkMode
  rw [hs, hst, hm]
  rfl

theorem checkBinds : (change x b os).checkBinds = x.checkBinds := by
  have hst : (change x b os).st = x.st := rfl
  have hs : (change x b os).syn = x.syn := rfl
  unfold Ctx.checkBinds
  simp only [hs, hst, h.storeSubscription, bindTarget_congr x (change x b os) rfl]
  rfl

theorem runeRefs : (change x b os).runeRefs = x.runeRefs := by
  unfold Ctx.runeRefs
  have h2 : (change x b os).refs.filter (·.isRune (change x b os).syn (change x b os).st
      (change x b os).opts (change x b os).c) = x.refs.filter (·.isRune x.syn x.st x.opts x.c) :=
    List.filter_congr fun r _ => h.isRune r
  rw [h2]
  rfl

theorem placementCode (f : FragOcc) (r : Rune) (p : RefParent) :
    (change x b os).placementCode f r p = x.placementCode f r p := by
  cases r with
  | host =>
    have := h.ce
    unfold elementFlag at this
    unfold Ctx.placementCode
    simp only
    exact congrArg (fun ce => if (f.place == .moduleScript || !ce) = true
      then some Code.host_invalid_placement else none) this
  | _ => rfl

theorem callDiags (r : RefOcc) (site : RefSite) (name : String) (spread : List Bool) (aw : Bool)
    (rest : List RefStep) : (change x b os).callDiags r site name spread aw rest =
      x.callDiags r site name spread aw rest := by
  unfold Ctx.callDiags
  simp only [h.placementCode]
  rfl

theorem runeDiags (r : RefOcc) : (change x b os).runeDiags r = x.runeDiags r := by
  have key : ∀ site sp (l : List RefStep) (n : String),
      Ctx.runeDiags.walk (change x b os) r site sp n l = Ctx.runeDiags.walk x r site sp n l := by
    intro site sp l
    induction l with
    | nil => intro n; simp only [Ctx.runeDiags.walk]
    | cons s l ih =>
      intro n
      cases s <;> simp only [Ctx.runeDiags.walk, ih, h.callDiags]
  unfold Ctx.runeDiags
  exact key _ _ _ _

theorem checkRunes : (change x b os).checkRunes = x.checkRunes := by
  unfold Ctx.checkRunes
  have : (change x b os).runeDiags = x.runeDiags := funext h.runeDiags
  rw [h.runeRefs, this]
  rfl

theorem legacyElementDiags (v : FragVisit) (ign : List String) (e : Element) :
    (change x b os).legacyElementDiags v ign e = x.legacyElementDiags v ign e := by
  unfold Ctx.legacyElementDiags
  rw [h.isCustomElement]
  rfl

theorem elementDiags (v : FragVisit) (ign : List String) (e : Element) :
    (change x b os).elementDiags v ign e = x.elementDiags v ign e := by
  unfold Ctx.elementDiags
  rw [h.legacyElementDiags]
  rfl

theorem fragmentDiags (v : FragVisit) : (change x b os).fragmentDiags v = x.fragmentDiags v := by
  unfold Ctx.fragmentDiags
  simp only [h.elementDiags]
  rfl

theorem checkLegacy : (change x b os).checkLegacy = x.checkLegacy := by
  unfold Ctx.checkLegacy
  rw [h.isCustomElement]
  simp only [reassigned_congr x (change x b os) rfl rfl rfl]
  rfl

end Same

/-! ## The groups that read the options elements -/

theorem filterMap_flatMap {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap (fun a => (f a).toList) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filterMap_cons, List.flatMap_cons, ← ih]; cases f a <;> rfl

section options
variable (x : Ctx) (b : Bool) (n : String)

theorem checkComponentWide_strip :
    (change x b (x.c.options.map (strip n))).checkComponentWide = x.checkComponentWide := by
  unfold Ctx.checkComponentWide
  have hv : (change x b (x.c.options.map (strip n))).visits = x.visits := rfl
  have ho : (change x b (x.c.options.map (strip n))).c.options = x.c.options.map (strip n) := rfl
  have h1 : ∀ es : List Element, ((x.c.options.map (strip n) ++ es).drop 1).map
      (fun e => diag .svelte_meta_duplicate e.span) =
      ((x.c.options ++ es).drop 1).map (fun e => diag .svelte_meta_duplicate e.span) := by
    intro es
    rw [List.map_drop, List.map_drop, List.map_append, List.map_append, List.map_map]
    rfl
  have h2 : (x.c.options.map (strip n)).filterMap (fun e => if e.children.isEmpty then none else
      some (diag .svelte_meta_invalid_content e.span)) = x.c.options.filterMap
        (fun e => if e.children.isEmpty then none else
          some (diag .svelte_meta_invalid_content e.span)) := by
    rw [List.filterMap_map]; rfl
  simp only [hv, ho, h1, h2]

/-- The rules for the attributes of `<svelte:options>` accept a `customElement` attribute whatever its
    value (its value is checked by ReadCustomElementOption). -/
theorem checkOptionsElement_strip :
    (change x b (x.c.options.map (strip "customElement"))).checkOptionsElement =
      x.checkOptionsElement := by
  unfold Ctx.checkOptionsElement
  show (x.c.options.map (strip "customElement")).flatMap _ = _
  rw [List.flatMap_map]
  congr 1
  funext e
  refine flatMap_strip _ _ e ?_
  intro i _ hk
  cases i with
  | «attribute» a =>
    have hn : a.name = "customElement" := by simpa [keeps] using hk
    have hv : x.invalidOptionValue a = false := by
      unfold Ctx.invalidOptionValue
      simp [hn]
    have hv' : (change x b (x.c.options.map (strip "customElement"))).invalidOptionValue a = false := hv
    simp [hn, hv']
  | _ => cases hk

theorem checkScriptWarnings_strip :
    (change x b (x.c.options.map (strip "customElement"))).checkScriptWarnings =
      x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings
  refine congr (congrArg HAppend.hAppend rfl) (congrArg (fun l => if x.runes then l else []) ?_)
  show ((x.c.options.map (strip "customElement")).take 1).flatMap _ = _
  rw [← List.map_take, List.flatMap_map]
  congr 1
  funext e
  simp only [filterMap_flatMap]
  refine flatMap_strip _ _ e ?_
  intro i _ hk
  cases i with
  | «attribute» a =>
    have hn : a.name = "customElement" := by simpa [keeps] using hk
    simp [hn]
  | _ => cases hk

/-- `Sole n os a`: there is one options element, and the attribute `a`, named `n`, is its only item
    that attr.duplicate compares under the name `n`: no other attribute and no `bind:` directive has
    this name (attr.duplicate, options.element.duplicate). -/
def Sole (n : String) (os : List Element) (a : Attribute) : Prop :=
  ∃ e, os = [e] ∧ e.attributes.filter (fun i =>
    match i with
    | .attribute a => a.name == n
    | .directive d => d.kind == .bind && d.name == n
    | _ => false) = [.attribute a]

theorem filter_single {α : Type} (p : α → Bool) {a : α} : ∀ {l : List α}, l.filter p = [a] →
    ∃ m r, l = m ++ a :: r ∧ (∀ i ∈ m, p i = false) ∧ (∀ i ∈ r, p i = false)
  | [], h => by cases h
  | i :: l, h => by
    cases hi : p i with
    | true =>
      rw [List.filter_cons_of_pos hi] at h
      have h2 := List.cons.inj h
      refine ⟨[], l, by rw [h2.1]; rfl, by simp, fun j hj => ?_⟩
      have := List.filter_eq_nil_iff.mp h2.2 j hj
      simpa using this
    | false =>
      rw [List.filter_cons_of_neg (by simp [hi])] at h
      obtain ⟨m, r, rfl, hm, hr⟩ := filter_single p h
      refine ⟨i :: m, r, rfl, fun j hj => ?_, hr⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hm j hj

theorem laterDups_seen {α : Type} (R : α → α → Bool) (k : α) (s : List α) :
    ∀ (l s' : List α), (∀ i ∈ l, R k i = false) →
      Ctx.laterDups R (s ++ k :: s') l = Ctx.laterDups R (s ++ s') l
  | [], _, _ => rfl
  | i :: l, s', h => by
    have ih := laterDups_seen R k s l (s' ++ [i]) (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hi := h i List.mem_cons_self
    rw [Ctx.laterDups, Ctx.laterDups]
    simp only [List.append_assoc, List.cons_append, List.any_append, List.any_cons, hi,
      Bool.false_or] at ih ⊢
    rw [ih]

/-- An element that is related to nothing, before or after it, can be left out. -/
theorem laterDups_drop {α : Type} (R : α → α → Bool) (k : α) (r : List α)
    (hr : ∀ i ∈ r, R k i = false) : ∀ (m s : List α), (∀ i ∈ s ++ m, R i k = false) →
      Ctx.laterDups R s (m ++ k :: r) = Ctx.laterDups R s (m ++ r)
  | [], s, h => by
    have : s.any (R · k) = false := by
      rw [List.any_eq_false]; intro i hi; simp [h i (by simp [hi])]
    simp only [List.nil_append]
    rw [Ctx.laterDups, this]
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have := laterDups_seen R k s r [] hr
    simpa using this
  | i :: m, s, h => by
    rw [List.cons_append, List.cons_append, Ctx.laterDups, Ctx.laterDups,
      laterDups_drop R k r hr m (s ++ [i]) (by simpa [or_assoc] using h)]

theorem Sole.split {n : String} {os : List Element} {a : Attribute} (h : Sole n os a) :
    ∃ e m r, os = [e] ∧ a.name = n ∧ e.attributes = m ++ .attribute a :: r ∧
      (strip n e).attributes = m ++ r ∧ (∀ i ∈ m ++ r, ∀ k, Ctx.attrKey i = some k →
        ¬(k.1 = 0 ∧ k.2.1 = n)) := by
  obtain ⟨e, he, hf⟩ := h
  have hn : a.name = n := by
    have := List.mem_filter.mp (by rw [hf]; exact List.mem_singleton_self _ :
      AttrItem.attribute a ∈ e.attributes.filter _)
    simpa using this.2
  obtain ⟨m, r, hl, hm, hr⟩ := filter_single _ hf
  have hall : ∀ i ∈ m ++ r, (match i with
      | .attribute a => a.name == n
      | .directive d => d.kind == .bind && d.name == n
      | _ => false) = false := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hm i hi
    · exact hr i hi
  refine ⟨e, m, r, he, hn, hl, ?_, ?_⟩
  · unfold strip
    dsimp only
    have keep : ∀ l : List AttrItem, (∀ i ∈ l, i ∈ m ++ r) → l.filter (keeps n) = l := by
      intro l hl
      rw [List.filter_eq_self]
      intro i hi
      have := hall i (hl i hi)
      cases i with
      | «attribute» b => simpa [keeps] using this
      | _ => rfl
    rw [hl, List.filter_append, List.filter_cons_of_neg (by simp [keeps, hn]),
      keep m (fun i hi => List.mem_append_left _ hi), keep r (fun i hi => List.mem_append_right _ hi)]
  · intro i hi k hk
    have := hall i hi
    cases i with
    | «attribute» b =>
      simp only [Ctx.attrKey] at hk
      split at hk <;> cases hk
      simpa using this
    | directive d =>
      simp only [Ctx.attrKey] at hk
      split at hk
      · rename_i hb
        split at hk <;> cases hk
        intro hc
        have hk : (d.kind == .bind) = true := by rw [hb]; rfl
        have hd : d.name = n := hc.2
        simp only [hk, hd, beq_self_eq_true, Bool.and_self] at this
        cases this
      all_goals first
        | (split at hk <;> cases hk <;> simp; done)
        | (cases hk; try simp; done)
    | _ => cases hk

/-- attr.duplicate for the options element without the attribute. -/
theorem laterDuplicates_strip {n : String} {os : List Element} {a : Attribute} (h : Sole n os a)
    (hthis : n ≠ "this") :
    (os.map (strip n)).flatMap (fun e => Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey)) =
      os.flatMap (fun e => Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey)) := by
  obtain ⟨e, m, r, rfl, hn, h1, h2, h3⟩ := h.split
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [h2, h1]
  have hk : Ctx.attrKey (.attribute a) = some (0, n, a.span) := by
    simp [Ctx.attrKey, hn, hthis]
  unfold Ctx.laterDuplicates
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons_some hk]
  congr 1
  symm
  have hall : ∀ k ∈ m.filterMap Ctx.attrKey ++ r.filterMap Ctx.attrKey, ¬(k.1 = 0 ∧ k.2.1 = n) := by
    intro k hk
    rw [← List.filterMap_append] at hk
    obtain ⟨i, hi, hk⟩ := List.mem_filterMap.mp hk
    exact h3 i hi k hk
  refine laterDups_drop _ _ _ ?_ _ _ ?_
  · intro k hk
    have := hall k (List.mem_append_right _ hk)
    rw [Bool.eq_false_iff]
    intro hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact this ⟨hc.1.symm, hc.2.symm⟩
  · intro k hk
    have := hall k (List.mem_append_left _ (by simpa using hk))
    rw [Bool.eq_false_iff]
    intro hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact this hc

theorem checkAttributeDuplicates_strip {a : Attribute} (h : Sole n x.c.options a) (hn : n ≠ "this") :
    (change x b (x.c.options.map (strip n))).checkAttributeDuplicates =
      x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates
  have ho : (change x b (x.c.options.map (strip n))).c.options = x.c.options.map (strip n) := rfl
  simp only [List.flatMap_append, ho, laterDuplicates_strip h hn]
  rfl

end options

end SvelteElements.Pkg00Front07
