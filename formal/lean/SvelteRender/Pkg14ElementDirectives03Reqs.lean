/-
  Annex D.6 (SvelteRender), work package 14-element-directives-03: the requirements on `class:`
  directives on the client, for the elements of `Pkg14ElementDirectives03Tree.lean`.

  Every theorem named after a requirement is about `run`, the function of the subcommand
  `class-directives`: the instance after mounting a template in one scope and updating it in any
  sequence of others. The hypotheses are `ClassLaws` (two oracles agree about `class` values; proved
  for the oracle of the subcommand), and `TagOK` for every start tag, which the early errors and the
  grammar guarantee: `distinct_names` derives different names from the absence of
  `attribute_duplicate` in `check`, and `verbatim_name` gives names without white space from a match
  of `ClassDirective`.

  * class.set, class.truthy, class.precedence, class.update: `class_set`, `class_truthy`,
    `class_precedence`, `class_position`, `class_update`;
  * class.no-attribute: `class_no_attribute`, `class_no_attribute_created`;
  * class.spread: `class_spread`;
  * class.svg: `class_svg`;
  * class.svelte-element: `class_svelte_element`, `class_svelte_element_run`,
    `class_svelte_element_none`, `class_svelte_element_render`;
  * class.name.verbatim: `verbatim_name`, `class_name_verbatim`;
  * class.shorthand: `class_shorthand`, `class_shorthand_reads`, `class_shorthand_store`,
    `class_shorthand_lowered`, `class_shorthand_rules`, `class_shorthand_reference`;
  * class.modifiers: `class_modifiers`, `class_modifiers_lowered`, `class_modifiers_rules`.
-/
import SvelteRender.Pkg14ElementDirectives03Tree
import SvelteSyntax.Pkg14ElementDirectives02
import SvelteStatic.RuleTheorems
import SvelteStatic.Pkg11Bindings01
import SvelteStatic.Pkg14ElementDirectives02Quoted

namespace SvelteRender.Pkg14ElementDirectives03

open SvelteCore
open SvelteRender.Lower (avalOf lowerAttrs identJs)
open SvelteRender.BindEventsExt.Markup (lastOf)

variable {V : Type}

/-! ## The base -/

/-- The `class` attribute of a start tag; the last one if there are several, which is an early error
    (attr.duplicate). -/
def classAttribute : List AttrItem → Option Attribute
  | [] => none
  | i :: is => (classAttribute is).or (match i with
    | .attribute a => if a.name = "class" then some a else none
    | _ => none)

theorem classAttribute_cons (i : AttrItem) (is : List AttrItem) :
    classAttribute (i :: is) = (classAttribute is).or (match i with
      | .attribute a => if a.name = "class" then some a else none
      | _ => none) := rfl

/-- Whether a value is converted with ToClassValue on a regular element (sec-class-attribute): an
    unquoted expression. -/
def unquoted : AttrValue → Bool
  | .expression _ _ _ => true
  | _ => false

/-- **What `base` is in ClassTokenSet(base, directives)** for a start tag in a scope
    (sec-classtokenset): with a spread attribute, ToClassAttribute(ToClassValue(v)) for the last
    `class` value `v` of the merged object (class.spread); otherwise that of the `class` attribute,
    wherever it is in the start tag; null without one. -/
def IsBase (X : SX V) (C : RCtx V) (dyn : Bool) (sc : Scope V) (items : List AttrItem)
    (b : Option String) : Prop :=
  if items.any isSpread then
    ∃ ps, mergedItems X C sc items = .ok ps ∧ classProp C (lastOf ps "class") = .ok b
  else match classAttribute items with
    | none => b = none
    | some a => attrBase C dyn sc (avalOf a.value) (unquoted a.value) = .ok b

theorem lastClass_lowered : ∀ {items : List AttrItem} {as : List RAttr}, lowerAttrs items = .ok as →
    lastClass as = (classAttribute items).map (fun a => (avalOf a.value, unquoted a.value))
  | [], as, h => by cases h; rfl
  | i :: is, as, h => by
    obtain ⟨tail, ht, hor, h1, -⟩ := lowerAttrs_ok h
    have ih := lastClass_lowered ht
    unfold classAttribute
    rw [lowerAttrs, ht] at h
    simp only [bind, Except.bind] at h
    cases i with
    | «attribute» a =>
      dsimp only at h ⊢
      by_cases hc : a.name = "class"
      · rw [ite_eq_left (by simpa using hc)] at h
        cases h
        rw [ite_eq_left hc, lastClass, ih]
        cases classAttribute is with
        | some b => rfl
        | none =>
          simp only [Option.map_none, Option.none_or, Option.map_some]
          cases a.value <;> rfl
      · rw [ite_eq_right (by simpa using hc)] at h
        rw [ite_eq_right hc, Option.or_none, ← ih]
        split at h
        · cases h; simp [lastClass]
        · split at h
          · split at h <;> cases h
            · simp [lastClass]
            · rfl
          · cases h; simp [lastClass]
    | directive d =>
      dsimp only at h ⊢
      rw [Option.or_none, ← ih]
      cases hk : d.kind <;> simp only [hk] at h <;>
        first
        | (cases h; done)
        | (cases h; first | rfl | simp [lastClass])
        | (split at h <;> cases h; simp [lastClass])
    | attach e sp => cases h; simpa using ih
    | spread e sp => cases h

/-- The items that are left out of the lowering are no `class` attribute. -/
theorem classAttribute_own (items : List AttrItem) :
    classAttribute (ownItems items) = classAttribute items := by
  induction items with
  | nil => rfl
  | cons i is ih =>
    unfold ownItems at *
    rw [List.filter_cons]
    split
    · rw [classAttribute_cons, classAttribute_cons, ih]
    · rename_i h
      rw [classAttribute_cons, ih]
      cases i with
      | «attribute» a => exact absurd rfl h
      | _ => simp

/-- A start tag that `lowerAttrs` supports is lowered as a whole. -/
theorem own_of_ok : ∀ {items : List AttrItem} {as : List RAttr}, lowerAttrs items = .ok as →
    ownItems items = items
  | [], _, _ => rfl
  | i :: is, as, h => by
    obtain ⟨tail, ht, -⟩ := lowerAttrs_ok h
    have ih := own_of_ok ht
    unfold ownItems at *
    rw [List.filter_cons_of_pos, ih]
    rw [lowerAttrs, ht] at h
    simp only [bind, Except.bind] at h
    cases i with
    | directive d =>
      cases hk : d.kind <;> simp only [hk] at h <;> simp only [isLowered, hk]
      · split at h
        · rename_i hn; exact hn
        · cases h
      · cases h
      · cases h
    | spread e sp => cases h
    | _ => rfl

theorem startTag_base {X : SX V} {C : RCtx V} {dyn : Bool} {sc : Scope V} {items : List AttrItem}
    {b : Option String} {ds : List (String × Bool)} (h : startTag X C dyn sc items = .ok (b, ds))
    (hd : classNames items ≠ []) : IsBase X C dyn sc items b := by
  have hn := startTag_names h
  obtain ⟨as, h1, h⟩ := bind_ok h
  unfold IsBase
  split at h
  · rename_i hs
    rw [ite_eq_left hs]
    obtain ⟨ps, h2, h⟩ := bind_ok h
    obtain ⟨ds', -, h⟩ := bind_ok h
    obtain ⟨b', h3, h⟩ := bind_ok h
    cases h
    exact ⟨ps, h2, h3⟩
  · rename_i hs
    rw [ite_eq_right hs]
    have hl : lowerAttrs (ownItems items) = .ok as := by
      unfold lowered at h1
      cases hl : lowerAttrs (ownItems items) with
      | error m => rw [hl] at h1; cases h1
      | ok as' => rw [hl] at h1; cases h1; rfl
    obtain ⟨acc, h2, h⟩ := bind_ok h
    have hb := fold_base h2
    cases h
    have hne : acc.classDirs.isEmpty = false := by
      cases hc : acc.classDirs with
      | nil => rw [hc] at hn; exact absurd hn.symm hd
      | cons _ _ => rfl
    rw [hne]
    rw [lastClass_lowered hl, classAttribute_own] at hb
    cases hca : classAttribute items with
    | none =>
      rw [hca] at hb
      simp only [Option.map_none] at hb
      simp only [Bool.false_eq_true, ite_false, hb]
      rfl
    | some a =>
      rw [hca] at hb
      obtain ⟨b', h3, h4⟩ := hb
      simp only [Bool.false_eq_true, ite_false, h4]
      exact h3

theorem class_mem_names {items : List AttrItem} {d : Directive} (hi : AttrItem.directive d ∈ items)
    (hk : d.kind = .class_) : d.name ∈ classNames items := by
  unfold classNames
  rw [List.mem_filterMap]
  exact ⟨_, hi, by simp [hk]⟩

theorem mem_conditions {items : List AttrItem} {d : Directive} (hi : AttrItem.directive d ∈ items)
    (hk : d.kind = .class_) : (d.name, condition d) ∈ conditions items := by
  unfold conditions
  rw [List.mem_filterMap]
  exact ⟨_, hi, by simp [hk]⟩

/-! ## class.set, class.truthy, class.precedence, class.update -/

section
variable {X : SX V} {C : RCtx V} {ts : List TNode} {scs : List (Scope V)} {sc : Scope V}
  {is : List (TInst V)} {h : Host V}

/-- The start tag of an element of an instance is a start tag of the template. -/
theorem host_tag {is : List (TInst V)} (hh : h ∈ hostsL ts is) (hr : run X C ts (scs ++ [sc]) = .ok is) :
    (h.hash, h.items) ∈ tagsL ts := by
  obtain ⟨js, h1, h2⟩ := run_snoc hr
  exact stepL_hosts X C sc (P := fun h => (h.hash, h.items) ∈ tagsL ts) (Q := fun _ => True)
    (T := fun p => p ∈ tagsL ts) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ hT _ _ => hT) ts js is h2
    (fun _ h => h) (fun _ _ => trivial) h hh

/-- **class.set**: after mounting a template and any sequence of updates, the class list of every
    element with `class:` directives is, as a set, ClassTokenSet(base, directives) with the scoping
    class of the element, where `base` is the class String of its `class` attribute or of its merged
    object, and the directives have the values of their condition expressions, all in the last scope. -/
theorem class_set (HL : ClassLaws X C) (hok : ∀ p ∈ tagsL ts, TagOK p)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is) (hd : classNames h.items ≠ []) :
    ∃ b ds, IsBase X C h.dyn sc h.items b ∧ evalDirs C sc (conditions h.items) = .ok ds ∧
      ∀ n, n ∈ h.classList ↔ n ∈ tokenSet b h.hash ds := by
  obtain ⟨b, ds, hs, hg⟩ := step_good HL hok hr h hh
  exact ⟨b, ds, startTag_base hs hd, startTag_dirs hs, hg.tokens⟩

/-- **class.truthy**: the class name of a `class:` directive is in the class list exactly when the
    value of its condition expression in the last scope is truthy, whatever the base, the scoping
    class, the other directives and the earlier values were. -/
theorem class_truthy (HL : ClassLaws X C) (hok : ∀ p ∈ tagsL ts, TagOK p)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is) {d : Directive}
    (hi : .directive d ∈ h.items) (hk : d.kind = .class_) :
    ∃ v, C.eval sc (condition d) = .ok v ∧ (d.name ∈ h.classList ↔ C.truthy v = true) := by
  obtain ⟨b, ds, hs, hg⟩ := step_good HL hok hr h hh
  obtain ⟨v, h1, h2⟩ := evalDirs_mem (startTag_dirs hs) (mem_conditions hi hk)
  refine ⟨v, h1, ?_⟩
  have hn : (ds.map (·.1)).Nodup := by
    rw [startTag_names hs]; exact (hok _ (host_tag hh hr)).distinct
  show d.name ∈ attrTokens h.st.cls.attr ↔ _
  rw [hg.tokens, mem_tokenSet, lastValue_of_mem hn h2]

/-- **class.precedence**: a class name that the base contains is in the class list exactly when the
    directive with that name, if there is one, is truthy; a truthy directive adds its name whether or
    not the base contains it; and the classes of the base that no directive names are unaffected. -/
theorem class_precedence (HL : ClassLaws X C) (hok : ∀ p ∈ tagsL ts, TagOK p)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is) (hd : classNames h.items ≠ []) :
    ∃ b, IsBase X C h.dyn sc h.items b ∧
      (∀ d, .directive d ∈ h.items → d.kind = .class_ → ∃ v, C.eval sc (condition d) = .ok v ∧
        (C.truthy v = false → d.name ∉ h.classList) ∧ (C.truthy v = true → d.name ∈ h.classList)) ∧
      ∀ n, n ∉ classNames h.items →
        (n ∈ h.classList ↔ (∃ s, b = some s ∧ n ∈ classTokens s) ∨ h.hash = some n) := by
  obtain ⟨b, ds, hs, hg⟩ := step_good HL hok hr h hh
  refine ⟨b, startTag_base hs hd, fun d hi hk => ?_, fun n hn => ?_⟩
  · obtain ⟨v, h1, h2⟩ := class_truthy HL hok hr hh hi hk
    exact ⟨v, h1, fun hf h' => absurd (h2.mp h') (by simp [hf]), h2.mpr⟩
  · have hl : lastValue n ds = none := by
      cases hl : lastValue n ds with
      | none => rfl
      | some b =>
        have := (lastValue_isSome n ds).mp (by simp [hl])
        rw [startTag_names hs] at this
        exact absurd this hn
    show n ∈ attrTokens h.st.cls.attr ↔ _
    rw [hg.tokens, mem_tokenSet, hl]

/-- **class.update**: from the instance after any earlier steps, a step in a new scope gives every
    element the class list of ClassTokenSet for the values in the new scope: of its directives when
    conditions changed, of its `class` attribute (or merged object) when that changed. A name keeps
    its membership when neither its directive nor its membership in the base and scoping class
    changed. -/
theorem class_update (HL : ClassLaws X C) (hok : ∀ p ∈ tagsL ts, TagOK p) {sc' : Scope V}
    {is' : List (TInst V)} (hr : run X C ts (scs ++ [sc]) = .ok is) (hu : stepL X C sc' ts is = .ok is')
    (hh : h ∈ hostsL ts is') (hd : classNames h.items ≠ []) :
    (∃ b ds, IsBase X C h.dyn sc' h.items b ∧ evalDirs C sc' (conditions h.items) = .ok ds ∧
      ∀ n, n ∈ h.classList ↔ n ∈ tokenSet b h.hash ds) ∧
    ∀ d, .directive d ∈ h.items → d.kind = .class_ →
      ∃ v, C.eval sc' (condition d) = .ok v ∧ (d.name ∈ h.classList ↔ C.truthy v = true) := by
  have hr' : run X C ts ((scs ++ [sc]) ++ [sc']) = .ok is' := by
    unfold run at hr ⊢
    rw [List.foldlM_append, hr]
    simp only [bind, Except.bind, List.foldlM_cons, hu, List.foldlM_nil]
    rfl
  exact ⟨class_set HL hok hr' hh hd, fun d hi hk => class_truthy HL hok hr' hh hi hk⟩

end

/-- **class.precedence, "whatever their relative order in the start tag"**: moving the `class`
    attribute of a start tag to another place changes neither the base nor the directives of
    ClassTokenSet (and so, by `class_set`, not the class list). -/
theorem class_position {a : Attribute} (ha : a.name = "class") {l r l' r' : List AttrItem}
    (hm : l ++ r = l' ++ r') (hn : classAttribute (l ++ r) = none) :
    classAttribute (l ++ .attribute a :: r) = some a ∧ classAttribute (l' ++ .attribute a :: r') = some a ∧
      conditions (l ++ .attribute a :: r) = conditions (l' ++ .attribute a :: r') := by
  have key : ∀ l r : List AttrItem, classAttribute (l ++ r) = none →
      classAttribute (l ++ .attribute a :: r) = some a := by
    intro l r h
    induction l with
    | nil =>
      show (classAttribute r).or _ = _
      rw [show classAttribute r = none from h]
      simp [ha]
    | cons i l ih =>
      rw [List.cons_append, classAttribute_cons] at h ⊢
      obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.mp h
      rw [ih h1]; rfl
  refine ⟨key l r hn, key l' r' (hm ▸ hn), ?_⟩
  have hc : ∀ l r : List AttrItem, conditions (l ++ .attribute a :: r) = conditions (l ++ r) := by
    intro l r; simp [conditions, List.filterMap_append]
  rw [hc, hc, hm]

/-! ## class.no-attribute -/

/-- **class.no-attribute**: after mounting, an element with `class:` directives has no `class`
    attribute exactly when ClassTokenSet(base, directives) is empty, when the base has no ASCII white
    space (with white space it is implementation-defined, Annex E). -/
theorem class_no_attribute {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {ts : List TNode}
    (hok : ∀ p ∈ tagsL ts, TagOK p) {sc : Scope V} {is : List (TInst V)} {h : Host V}
    (hr : run X C ts [sc] = .ok is) (hh : h ∈ hostsL ts is) (hd : classNames h.items ≠ []) :
    ∃ b ds, IsBase X C h.dyn sc h.items b ∧ evalDirs C sc (conditions h.items) = .ok ds ∧
      ((∀ s ∈ b, NoWs s.toList) → (h.st.cls.attr = none ↔ tokenSet b h.hash ds = [])) := by
  obtain ⟨js, h1, h2⟩ := run_snoc (scs := []) hr
  cases h1
  refine stepL_hosts X C sc
    (P := fun h => classNames h.items ≠ [] → ∃ b ds, IsBase X C h.dyn sc h.items b ∧
      evalDirs C sc (conditions h.items) = .ok ds ∧
      ((∀ s ∈ b, NoWs s.toList) → (h.st.cls.attr = none ↔ tokenSet b h.hash ds = [])))
    (Q := fun h => ∃ ns, h.st = fresh ns) (T := TagOK) (fun _ _ _ ns => ⟨ns, rfl⟩) ?_ ts [] is h2 hok
    (by rw [hostsL_nil]; intro _ h; cases h) h hh hd
  rintro dyn hash items st st' hT ⟨ns, hst⟩ he hd
  obtain ⟨b, ds, hs, hc⟩ := elStep_ok HL he
  have hn := startTag_names hs
  refine ⟨b, ds, startTag_base hs hd, startTag_dirs hs, fun hb => ?_⟩
  show st'.cls.attr = none ↔ _
  rw [hc]
  cases hst
  exact mount_attribute ns (by rw [hn]; exact hT.distinct)
    (fun d hd => hT.names _ (hn ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)) hT.scoping hb

/-- **class.no-attribute, an element that is mounted later**: when a step creates the element of a
    `<svelte:element>` (there was none, or it had another tag), that element has no `class` attribute
    exactly when ClassTokenSet(base, directives) is empty, for a base without ASCII white space; and
    its content is mounted as a fragment of its own, so that `class_no_attribute` holds for every
    element in it. -/
theorem class_no_attribute_created {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {ns : Ns} {te : Js}
    {hash : Option String} {items : List AttrItem} {kids : List TNode} (hT : TagOK (hash, items))
    {sc : Scope V} {x : Option (TInst V)} {t : String} {st : ElSt V} {ks : List (TInst V)}
    (hx : ∀ t0 st0 ks0, x = some (.dyn t0 st0 ks0) → t0 ≠ t)
    (hs : stepN X C sc (.dyn ns te hash items kids) x = .ok (.dyn t st ks)) (hd : classNames items ≠ []) :
    (∃ b ds, IsBase X C true sc items b ∧ evalDirs C sc (conditions items) = .ok ds ∧
      ((∀ s ∈ b, NoWs s.toList) → (st.cls.attr = none ↔ tokenSet b hash ds = []))) ∧
    run X C kids [sc] = .ok ks := by
  have hk : ∀ ns', keptDyn ns' t x = (fresh ns', []) := by
    intro ns'
    rcases x with _ | ⟨_, _⟩ | _ | ⟨t0, _, _⟩ <;> unfold keptDyn <;> dsimp only
    rw [ite_eq_right (hx _ _ _ rfl)]
  rw [stepN] at hs
  obtain ⟨v, -, hs⟩ := bind_ok hs
  split at hs
  · split at hs
    · rename_i t' _
      obtain ⟨st', h1, hs⟩ := bind_ok hs
      obtain ⟨ks', h2, hs⟩ := bind_ok hs
      cases hs
      rw [hk] at h1 h2
      obtain ⟨b, ds, h3, hc⟩ := elStep_ok HL h1
      have hn := startTag_names h3
      refine ⟨⟨b, ds, startTag_base h3 hd, startTag_dirs h3, fun hb => ?_⟩, ?_⟩
      · rw [hc]
        exact mount_attribute _ (by rw [hn]; exact hT.distinct)
          (fun d hd => hT.names _ (hn ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)) hT.scoping hb
      · unfold run
        rw [List.foldlM_cons, h2]; rfl
    · cases hs
  · cases hs

/-! ## class.spread -/

/-- **class.spread**: on an element with a spread attribute, on mount and after every update (each
    recomputes the merged object), the base is the class of the last `class` in the source order of
    the attributes and spread properties, converted with ToClassValue, also when an earlier merged
    object had a `class` that is gone; and the directives are applied on top of it. -/
theorem class_spread {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {ts : List TNode}
    (hok : ∀ p ∈ tagsL ts, TagOK p) {scs : List (Scope V)} {sc : Scope V} {is : List (TInst V)}
    {h : Host V} (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hs : h.items.any isSpread = true) :
    ∃ ps b ds, mergedItems X C sc h.items = .ok ps ∧
      (match lastOf ps "class" with
        | some v => C.classOf true v = .ok b
        | none => b = none) ∧
      evalDirs C sc (conditions h.items) = .ok ds ∧ ∀ n, n ∈ h.classList ↔ n ∈ tokenSet b h.hash ds := by
  obtain ⟨b, ds, hst, hg⟩ := step_good HL hok hr h hh
  have hd := startTag_dirs hst
  obtain ⟨as, -, hst⟩ := bind_ok hst
  rw [ite_eq_left hs] at hst
  obtain ⟨ps, h2, hst⟩ := bind_ok hst
  obtain ⟨ds', -, hst⟩ := bind_ok hst
  obtain ⟨b', h3, hst⟩ := bind_ok hst
  cases hst
  refine ⟨ps, b, ds, h2, ?_, hd, hg.tokens⟩
  cases hl : lastOf ps "class" with
  | none => rw [hl] at h3; cases h3; rfl
  | some v => rw [hl] at h3; exact h3

/-! ## class.svg -/

/-- **class.svg**: an element in any namespace, mounted and updated in any sequence of scopes, has the
    same `class` content attribute after each step as an HTML element with the same start tag, and
    the evaluations fail in the same cases. (`class_set` and the other theorems hold for elements of
    every namespace as well.) -/
theorem class_svg (X : SX V) (C : RCtx V) (dyn : Bool) (hash : Option String) (items : List AttrItem)
    (ns : Ns) (scs : List (Scope V)) :
    (scs.foldlM (fun st sc => elStep X C dyn sc hash items st) (fresh ns)).map (·.cls.attr) =
      (scs.foldlM (fun st sc => elStep X C dyn sc hash items st) (fresh .html)).map (·.cls.attr) := by
  have one : ∀ (sc : Scope V) (st : ElSt V),
      elStep X C dyn sc hash items { st with cls := { st.cls with ns := ns } } =
        (elStep X C dyn sc hash items st).map (fun st => { st with cls := { st.cls with ns := ns } }) := by
    intro sc st
    unfold elStep
    cases lowered (V := V) items with
    | error m => rfl
    | ok as =>
      simp only [bind, Except.bind, setClass_ns]
      split
      · cases mergedItems X C sc items with
        | error m => rfl
        | ok ps =>
          cases evalDirs C sc (dirsOf as) with
          | error m => rfl
          | ok ds =>
            dsimp only
            generalize classProp C _ = r
            cases r <;> rfl
      · cases classIn C dyn sc as <;> rfl
  have all : ∀ (scs : List (Scope V)) (st : ElSt V),
      scs.foldlM (fun st sc => elStep X C dyn sc hash items st) { st with cls := { st.cls with ns := ns } } =
        (scs.foldlM (fun st sc => elStep X C dyn sc hash items st) st).map
          (fun st => { st with cls := { st.cls with ns := ns } }) := by
    intro scs
    induction scs with
    | nil => intro st; rfl
    | cons sc scs ih =>
      intro st
      rw [List.foldlM_cons, List.foldlM_cons, one]
      cases elStep X C dyn sc hash items st with
      | error m => rfl
      | ok st' => exact ih st'
  have := all scs (fresh .html)
  rw [show ({ (fresh .html : ElSt V) with cls := { (fresh .html : ElSt V).cls with ns := ns } } : ElSt V) =
    fresh ns from rfl] at this
  rw [this]
  cases scs.foldlM (fun st sc => elStep X C dyn sc hash items st) (fresh .html : ElSt V) <;> rfl

/-! ## class.svelte-element -/

/-- **class.svelte-element**: whenever the tag expression of a `<svelte:element>` is a truthy String,
    a step renders an element with that tag (kept, or created when the tag changed or there was
    none), and the directives apply to it: its class list is ClassTokenSet of the values of its start
    tag in the scope of the step, where the `class` attribute is converted with ToClassValue. -/
theorem class_svelte_element {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {ns : Ns} {te : Js}
    {hash : Option String} {items : List AttrItem} {kids : List TNode} (hT : TagOK (hash, items))
    {sc : Scope V} {x : Option (TInst V)} {x' : TInst V}
    (hx : ∀ y ∈ x, ∀ h ∈ hostsN (.dyn ns te hash items kids) y, Was h.hash h.items h.st)
    (hs : stepN X C sc (.dyn ns te hash items kids) x = .ok x') {v : V} {t : String}
    (hv : C.eval sc te = .ok v) (ht : C.truthy v = true) (hst : C.string? v = some t) :
    ∃ st ks, x' = .dyn t st ks ∧ Now X C sc ⟨true, hash, items, st⟩ := by
  rw [stepN, hv] at hs
  simp only [bind, Except.bind, ht, ite_true, hst] at hs
  obtain ⟨st, h1, hs⟩ := bind_ok hs
  obtain ⟨ks, h2, hs⟩ := bind_ok hs
  cases hs
  exact ⟨st, ks, rfl, elStep_now HL hT
    (kept_dyn (Q := fun h => Was h.hash h.items h.st) (fun _ _ _ _ => .inl rfl) hx).1 h1⟩

/-- **class.svelte-element, after any steps**: a `<svelte:element>` whose tag is a truthy String in the
    last scope renders an element with that tag, whose class list is ClassTokenSet for its start tag in
    that scope, whatever its tags, elements and values were before. -/
theorem class_svelte_element_run {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {ns : Ns} {te : Js}
    {hash : Option String} {items : List AttrItem} {kids : List TNode}
    (hok : ∀ p ∈ tagsL [.dyn ns te hash items kids], TagOK p) (hd : classNames items ≠ [])
    {scs : List (Scope V)} {sc : Scope V} {is : List (TInst V)}
    (hr : run X C [.dyn ns te hash items kids] (scs ++ [sc]) = .ok is) {v : V} {t : String}
    (hv : C.eval sc te = .ok v) (ht : C.truthy v = true) (hst : C.string? v = some t) :
    ∃ st ks b ds, is = [.dyn t st ks] ∧ IsBase X C true sc items b ∧
      evalDirs C sc (conditions items) = .ok ds ∧ ∀ n, n ∈ attrTokens st.cls.attr ↔ n ∈ tokenSet b hash ds := by
  obtain ⟨js, h1, h2⟩ := run_snoc hr
  have hw := run_was HL hok scs [] js (by rw [hostsL_nil]; intro _ h; cases h) h1
  rw [stepL] at h2
  obtain ⟨a, h3, h2⟩ := bind_ok h2
  obtain ⟨rest, h4, h2⟩ := bind_ok h2
  rw [stepL] at h4
  cases h4; cases h2
  obtain ⟨st, ks, rfl, b, ds, hs, hg⟩ := class_svelte_element HL (hok (hash, items) (by simp [tagsL, tagsN])) (by
    intro y hy h hh
    cases js with
    | nil => cases hy
    | cons j js => cases hy; exact hw h (by simp [hostsL, hh])) h3 hv ht hst
  exact ⟨st, ks, b, ds, rfl, startTag_base hs hd, startTag_dirs hs, hg.tokens⟩

/-- A falsy tag renders no element, so there is none for the directives (svelte-element.falsy). -/
theorem class_svelte_element_none {X : SX V} {C : RCtx V} {ns : Ns} {te : Js} {hash : Option String}
    {items : List AttrItem} {kids : List TNode} {sc : Scope V} {x : Option (TInst V)} {v : V}
    (hv : C.eval sc te = .ok v) (ht : C.truthy v = false) :
    stepN X C sc (.dyn ns te hash items kids) x = .ok .none := by
  rw [stepN, hv]
  simp only [bind, Except.bind, ht, Bool.false_eq_true, ite_false]
  rfl

theorem attrsOf_classes {C : RCtx V} {dyn : Bool} {sc : Scope V} {as : List RAttr} {d : EData V}
    (h : attrsOf C dyn sc as = .ok d) (hd : dirsOf as ≠ []) :
    ∃ b ds, classIn C dyn sc as = .ok (b, ds) ∧
      ∀ n, n ∈ d.classes.getD [] ↔ n ∈ tokenSet b none ds := by
  obtain ⟨acc, h1, h⟩ := bind_ok h
  cases h
  obtain ⟨ds, h2, h3⟩ := fold_dirs h1
  have hne : acc.classDirs ≠ [] := by
    have h3 : acc.classDirs = ds := h3
    rw [h3]
    rintro rfl
    have := evalDirs_names h2
    exact hd (by simpa using this.symm)
  refine ⟨acc.classDirBase.join, acc.classDirs, ?_, fun n => ?_⟩
  · unfold classIn
    rw [h1]
    show Except.ok _ = _
    rw [show acc.classDirs.isEmpty = false from by simpa using hne]
    rfl
  · dsimp only
    rw [classState_tokenSet _ _ hne]
    split
    · rename_i he
      rw [List.isEmpty_iff] at he
      rw [he]; rfl
    · rfl

/-- **The class that `render` gives an element with directives is the same**, for a regular element
    (class.set) and for the element of a `<svelte:element>` (class.svelte-element): for an element
    without a spread attribute and without a scoping class, the classes of the element data that
    `render`, `mount` and `update` compute (`attrsOf`) are the class list that a run of the element
    here leaves, from any earlier state. -/
theorem class_svelte_element_render {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {dyn : Bool} {sc : Scope V}
    {items : List AttrItem} (hT : TagOK (none, items)) (hns : items.any isSpread = false)
    (hd : classNames items ≠ []) {st st' : ElSt V} (hw : Was none items st)
    (he : elStep X C dyn sc none items st = .ok st') {as : List RAttr} (hl : lowerAttrs items = .ok as)
    {d : EData V} (ha : attrsOf C dyn sc as = .ok d) (n : String) :
    n ∈ (Host.mk dyn none items st').classList ↔ n ∈ d.classes.getD [] := by
  obtain ⟨b, ds, hs, hg⟩ := elStep_now HL hT hw he
  have hne : dirsOf as ≠ [] := by
    intro h0
    apply hd
    rw [← conditions_names, ← lowerAttrs_dirs hl, h0]; rfl
  obtain ⟨b', ds', h1, h2⟩ := attrsOf_classes ha hne
  have : startTag X C dyn sc items = .ok (b', ds') := by
    unfold startTag lowered
    rw [own_of_ok hl, hl]
    simp only [bind, Except.bind, hns, Bool.false_eq_true, ite_false]
    exact h1
  rw [this] at hs
  cases hs
  rw [h2]
  exact hg.tokens n

/-! ## Start tags with the same values -/

/-- The condition expression has the same value whatever its position in the source: evaluation reads
    the text of an expression (ECMA-262), not where it is. -/
def TextLaw (C : RCtx V) : Prop :=
  ∀ (sc : Scope V) (e e' : Js), e.kind = e'.kind → e.text = e'.text → C.eval sc e = C.eval sc e'

/-- Two start tags that differ only in how their `class:` directives are written: at each place the
    same item, or two `class:` directives with the same class name whose condition expressions have
    the same value in every scope. -/
inductive SameTag (C : RCtx V) : List AttrItem → List AttrItem → Prop
  | nil : SameTag C [] []
  | same (i : AttrItem) {is is' : List AttrItem} : SameTag C is is' → SameTag C (i :: is) (i :: is')
  | dir {d d' : Directive} {is is' : List AttrItem} : d.kind = .class_ → d'.kind = .class_ →
      d.name = d'.name → (∀ sc, C.eval sc (condition d) = C.eval sc (condition d')) →
      SameTag C is is' → SameTag C (.directive d :: is) (.directive d' :: is')

/-- The same for lowered start tags. -/
inductive SameLow (C : RCtx V) : List RAttr → List RAttr → Prop
  | nil : SameLow C [] []
  | same (a : RAttr) {as as' : List RAttr} : SameLow C as as' → SameLow C (a :: as) (a :: as')
  | dir (n : String) {e e' : Js} {as as' : List RAttr} : (∀ sc, C.eval sc e = C.eval sc e') →
      SameLow C as as' → SameLow C (.classDir n e :: as) (.classDir n e' :: as')

theorem SameLow.append {C : RCtx V} (pre : List RAttr) {as as' : List RAttr} (h : SameLow C as as') :
    SameLow C (pre ++ as) (pre ++ as') := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact .same a ih

/-- What an item adds to the lowered start tag does not depend on the items after it. -/
theorem lowerAttrs_one (i : AttrItem) {is : List AttrItem} {tail : List RAttr} (h : lowerAttrs is = .ok tail) :
    lowerAttrs (i :: is) = (lowerAttrs [i]).map (· ++ tail) := by
  have h0 : lowerAttrs [] = .ok [] := rfl
  rw [lowerAttrs, h]
  conv => rhs; rw [lowerAttrs, h0]
  simp only [bind, Except.bind]
  cases i with
  | «attribute» a =>
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · split <;> rfl
        · rfl
  | directive d =>
    dsimp only
    cases d.kind <;> dsimp only <;> first | rfl | (split <;> rfl)
  | attach e sp => rfl
  | spread e sp => rfl

theorem lowerAttrs_cons (i : AttrItem) :
    (∃ m, ∀ is tail, lowerAttrs is = .ok tail → lowerAttrs (i :: is) = .error m) ∨
    (∃ pre : List RAttr, ∀ is tail, lowerAttrs is = .ok tail → lowerAttrs (i :: is) = .ok (pre ++ tail)) := by
  cases h : lowerAttrs [i] with
  | error m => exact .inl ⟨m, fun is tail ht => by rw [lowerAttrs_one i ht, h]; rfl⟩
  | ok pre => exact .inr ⟨pre, fun is tail ht => by rw [lowerAttrs_one i ht, h]; rfl⟩

theorem lowerAttrs_error (i : AttrItem) {is : List AttrItem} {m : String} (h : lowerAttrs is = .error m) :
    lowerAttrs (i :: is) = .error m := by rw [lowerAttrs, h]; rfl

theorem lowerAttrs_dir {d : Directive} (hk : d.kind = .class_) {is : List AttrItem} {tail : List RAttr}
    (h : lowerAttrs is = .ok tail) :
    lowerAttrs (.directive d :: is) = .ok (.classDir d.name (condition d) :: tail) := by
  rw [lowerAttrs, h]
  simp only [bind, Except.bind, hk]
  rfl

theorem lowerAttrs_same {C : RCtx V} {is is' : List AttrItem} (h : SameTag C is is') :
    (∃ m, lowerAttrs (ownItems is) = .error m ∧ lowerAttrs (ownItems is') = .error m) ∨
    ∃ as as', lowerAttrs (ownItems is) = .ok as ∧ lowerAttrs (ownItems is') = .ok as' ∧ SameLow C as as' := by
  induction h with
  | nil => exact .inr ⟨[], [], rfl, rfl, .nil⟩
  | same i _ ih =>
    by_cases hs : isLowered i = true
    case neg =>
      unfold ownItems at *
      rw [List.filter_cons_of_neg hs, List.filter_cons_of_neg hs]
      exact ih
    case pos =>
      unfold ownItems at *
      rw [List.filter_cons_of_pos hs, List.filter_cons_of_pos hs]
      rcases ih with ⟨m, h1, h2⟩ | ⟨as, as', h1, h2, h3⟩
      · exact .inl ⟨m, lowerAttrs_error i h1, lowerAttrs_error i h2⟩
      · rcases lowerAttrs_cons i with ⟨m, hm⟩ | ⟨pre, hp⟩
        · exact .inl ⟨m, hm _ _ h1, hm _ _ h2⟩
        · exact .inr ⟨_, _, hp _ _ h1, hp _ _ h2, h3.append pre⟩
  | dir hk hk' hn he _ ih =>
    unfold ownItems at *
    rw [List.filter_cons_of_pos (by simp [isLowered, hk]), List.filter_cons_of_pos (by simp [isLowered, hk'])]
    rcases ih with ⟨m, h1, h2⟩ | ⟨as, as', h1, h2, h3⟩
    · exact .inl ⟨m, lowerAttrs_error _ h1, lowerAttrs_error _ h2⟩
    · refine .inr ⟨_, _, lowerAttrs_dir hk h1, lowerAttrs_dir hk' h2, ?_⟩
      rw [← hn]
      exact .dir _ he h3

theorem SameLow.evalDirs {C : RCtx V} {as as' : List RAttr} (h : SameLow C as as') (sc : Scope V) :
    evalDirs C sc (dirsOf as) = evalDirs C sc (dirsOf as') := by
  induction h with
  | nil => rfl
  | same a _ ih =>
    unfold dirsOf at *
    rw [List.filterMap_cons, List.filterMap_cons]
    cases a <;> simp only [ih]
    rename_i n e
    simp only [Pkg14ElementDirectives03.evalDirs, ih]
  | dir n he _ ih =>
    show Pkg14ElementDirectives03.evalDirs C sc ((n, _) :: dirsOf _) =
      Pkg14ElementDirectives03.evalDirs C sc ((n, _) :: dirsOf _)
    simp only [Pkg14ElementDirectives03.evalDirs, ih, he]

theorem SameLow.classIn {C : RCtx V} {as as' : List RAttr} (h : SameLow C as as') (dyn : Bool) (sc : Scope V) :
    classIn C dyn sc as = classIn C dyn sc as' := by
  have : ∀ acc, as.foldlM (attrStep C dyn sc) acc = as'.foldlM (attrStep C dyn sc) acc := by
    induction h with
    | nil => intro acc; rfl
    | same a _ ih =>
      intro acc
      rw [List.foldlM_cons, List.foldlM_cons]
      congr 1; funext acc'; exact ih acc'
    | dir n he _ ih =>
      intro acc
      rw [List.foldlM_cons, List.foldlM_cons]
      simp only [attrStep, he]
      congr 1; funext acc'; exact ih acc'
  unfold Pkg14ElementDirectives03.classIn
  rw [this]

theorem SameTag.spread {C : RCtx V} {is is' : List AttrItem} (h : SameTag C is is') :
    is.any isSpread = is'.any isSpread := by
  induction h with
  | nil => rfl
  | same i _ ih => simp [ih]
  | dir _ _ _ _ _ ih => simp [ih, isSpread]

theorem SameTag.merged {C : RCtx V} {is is' : List AttrItem} (h : SameTag C is is') (X : SX V) (sc : Scope V) :
    mergedItems X C sc is = mergedItems X C sc is' := by
  induction h with
  | nil => rfl
  | same i _ ih => cases i <;> simp only [mergedItems, ih]
  | dir _ _ _ _ _ ih => simp only [mergedItems, ih]

/-- **Two such start tags have the same effect** on an element in every state, in every scope. -/
theorem elStep_same {C : RCtx V} {is is' : List AttrItem} (h : SameTag C is is') (X : SX V) (dyn : Bool)
    (sc : Scope V) (hash : Option String) (st : ElSt V) :
    elStep X C dyn sc hash is st = elStep X C dyn sc hash is' st := by
  unfold elStep lowered
  rcases lowerAttrs_same h with ⟨m, h1, h2⟩ | ⟨as, as', h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [bind, Except.bind]
    rw [h.spread, h.merged X sc, h3.evalDirs sc, h3.classIn dyn sc]

mutual
/-- The template with the items of every start tag rewritten. -/
def mapT (f : AttrItem → AttrItem) : TNode → TNode
  | .el ns tag hash items kids => .el ns tag hash (items.map f) (mapTs f kids)
  | .dyn ns te hash items kids => .dyn ns te hash (items.map f) (mapTs f kids)
/-- The fragment with the items of every start tag rewritten. -/
def mapTs (f : AttrItem → AttrItem) : List TNode → List TNode
  | [] => []
  | t :: ts => mapT f t :: mapTs f ts
end

section
variable (X : SX V) (C : RCtx V) {f : AttrItem → AttrItem}

mutual
theorem stepN_map (hf : ∀ items, SameTag C (items.map f) items) (sc : Scope V) :
    ∀ (t : TNode) (x : Option (TInst V)), stepN X C sc (mapT f t) x = stepN X C sc t x
  | .el ns tag hash items kids, x => by
    rw [mapT, stepN, stepN, elStep_same (hf items)]
    simp only [stepL_map hf sc kids]
  | .dyn ns te hash items kids, x => by
    rw [mapT, stepN, stepN]
    simp only [elStep_same (hf items), stepL_map hf sc kids]
theorem stepL_map (hf : ∀ items, SameTag C (items.map f) items) (sc : Scope V) :
    ∀ (ts : List TNode) (xs : List (TInst V)), stepL X C sc (mapTs f ts) xs = stepL X C sc ts xs
  | [], xs => by rw [mapTs]
  | t :: ts, xs => by
    rw [mapTs, stepL, stepL, stepN_map hf sc t]
    simp only [stepL_map hf sc ts]
end

theorem run_map (hf : ∀ items, SameTag C (items.map f) items) (ts : List TNode) (scs : List (Scope V)) :
    run X C (mapTs f ts) scs = run X C ts scs := by
  unfold run
  congr 1; funext is sc
  exact stepL_map X C hf sc ts is

end

/-! ## class.shorthand -/

/-- A shorthand `class:` directive written with its value, `class:name={name}`: the expression is the
    text of the class name, at any position `at_` in the source. The other items are kept. -/
def longhand (at_ : Directive → Span) : AttrItem → AttrItem
  | .directive d =>
    if d.kind = .class_ ∧ d.value = none then
      .directive { d with value := some (.expression ⟨.expression, at_ d, d.name⟩ false (at_ d)) }
    else .directive d
  | i => i

theorem longhand_same {C : RCtx V} (ht : TextLaw C) (at_ : Directive → Span) :
    ∀ items : List AttrItem, SameTag C (items.map (longhand at_)) items
  | [] => .nil
  | i :: is => by
    have ih := longhand_same ht at_ is
    rw [List.map_cons]
    cases i with
    | directive d =>
      by_cases h : d.kind = .class_ ∧ d.value = none
      · rw [show longhand at_ (.directive d) = _ from ite_eq_left h]
        refine .dir h.1 h.1 rfl (fun sc => ht sc _ _ ?_ ?_) ih
        · simp [condition, h.2, identJs, AttrValue.singleExpression?]
        · simp [condition, h.2, identJs, AttrValue.singleExpression?]
      · rw [show longhand at_ (.directive d) = .directive d from ite_eq_right h]
        exact .same _ ih
    | _ => exact .same _ ih

/-- **class.shorthand**: in every template, writing every shorthand directive `class:name` as
    `class:name={name}` changes nothing: mounting and any sequence of updates give the same
    instance, for every name (also `$active`) and with or without spread attributes. -/
theorem class_shorthand (X : SX V) {C : RCtx V} (ht : TextLaw C) (at_ : Directive → Span)
    (ts : List TNode) (scs : List (Scope V)) :
    run X C (mapTs (longhand at_) ts) scs = run X C ts scs :=
  run_map X C (longhand_same ht at_) ts scs

/-- **class.shorthand, the lowered start tag**: `class:name` and `class:name={name}` are lowered to the
    same start tag. `render`, `update` and the server model `ssr` read the `class:` directives of an
    element only through `lowerAttrs`, so this is the equivalence in server rendering too. -/
theorem class_shorthand_lowered (items : List AttrItem) :
    lowerAttrs (items.map (longhand (·.nameSpan))) = lowerAttrs items := by
  induction items with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, lowerAttrs, lowerAttrs, ih]
    cases i with
    | directive d =>
      by_cases h : d.kind = .class_ ∧ d.value = none
      · rw [show longhand (·.nameSpan) (.directive d) = _ from ite_eq_left h]
        simp only [h.1, h.2]
        rfl
      · rw [show longhand (·.nameSpan) (.directive d) = .directive d from ite_eq_right h]
    | _ => rfl

/-- An expression that is one identifier has the value of the innermost binding with that name
    (ECMA-262 13.1.3, sec-resolvebinding); `Ident` are the texts that are identifiers. -/
def IdentLaw (C : RCtx V) (Ident : String → Prop) : Prop :=
  ∀ (sc : Scope V) (sp : Span) (n x : String) (v : V), Ident n →
    sc.find? (fun b => b.1 == n) = some (x, .val v) → C.eval sc ⟨.expression, sp, n⟩ = .ok v

/-- **class.shorthand, the value**: a shorthand directive toggles the class of its name according to
    the value of the variable of that name in the last scope. -/
theorem class_shorthand_reads {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {Ident : String → Prop}
    (hi : IdentLaw C Ident) {ts : List TNode} (hok : ∀ p ∈ tagsL ts, TagOK p) {scs : List (Scope V)}
    {sc : Scope V} {is : List (TInst V)} {h : Host V} (hr : run X C ts (scs ++ [sc]) = .ok is)
    (hh : h ∈ hostsL ts is) {d : Directive} (hd : .directive d ∈ h.items) (hk : d.kind = .class_)
    (hv : d.value = none) (hn : Ident d.name) {x : String} {v : V}
    (hs : sc.find? (fun b => b.1 == d.name) = some (x, .val v)) :
    d.name ∈ h.classList ↔ C.truthy v = true := by
  obtain ⟨w, h1, h2⟩ := class_truthy HL hok hr hh hd hk
  have : condition d = ⟨.expression, d.nameSpan, d.name⟩ := by simp [condition, hv, identJs]
  rw [this, hi sc _ _ x v hn hs] at h1
  cases h1
  exact h2

/-- The scope of a template with store subscriptions (sec-store-subscriptions): `$name` is bound to the
    current value of the store that the variable `name` holds. -/
def withStores (stores : List (String × V)) (sc : Scope V) : Scope V :=
  stores.map (fun p => ("$" ++ p.1, .val p.2)) ++ sc

/-- **class.shorthand, a store subscription**: `class:$active` toggles the class `$active` according to
    the current value of the store `active`. -/
theorem class_shorthand_store {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {Ident : String → Prop}
    (hi : IdentLaw C Ident) {ts : List TNode} (hok : ∀ p ∈ tagsL ts, TagOK p) {scs : List (Scope V)}
    {sc : Scope V} {stores : List (String × V)} {is : List (TInst V)} {h : Host V}
    (hr : run X C ts (scs ++ [withStores stores sc]) = .ok is) (hh : h ∈ hostsL ts is) {d : Directive}
    (hd : .directive d ∈ h.items) (hk : d.kind = .class_) (hv : d.value = none) {store : String}
    (hname : d.name = "$" ++ store) (hn : Ident d.name) {v : V} (hs : stores.lookup store = some v) :
    ("$" ++ store) ∈ h.classList ↔ C.truthy v = true := by
  rw [← hname]
  refine class_shorthand_reads HL hi hok hr hh hd hk hv hn (x := "$" ++ store) ?_
  unfold withStores
  rw [List.find?_append]
  have : (stores.map (fun p => ("$" ++ p.1, Bind.val p.2))).find? (fun b => b.1 == d.name) =
      some ("$" ++ store, .val v) := by
    rw [hname]
    clear hr hh hd hname hn
    induction stores with
    | nil => cases hs
    | cons p ps ih =>
      obtain ⟨m, w⟩ := p
      rw [List.lookup_cons] at hs
      rw [List.map_cons, List.find?_cons]
      by_cases hm : store = m
      · subst hm
        simp only [beq_self_eq_true] at hs ⊢
        cases hs; rfl
      · have h1 : (store == m) = false := by simpa using hm
        have h2 : (("$" ++ m : String) == "$" ++ store) = false := by
          rw [beq_eq_false_iff_ne]
          intro he
          apply hm
          have := congrArg String.toList he
          rw [String.toList_append, String.toList_append] at this
          exact (String.toList_inj.mp (List.append_cancel_left this)).symm
        rw [h1] at hs
        dsimp only
        rw [h2]
        exact ih hs
  rw [this]
  rfl

section static
open SvelteStatic SvelteStatic.Pkg14ElementDirectives02
open SvelteStatic.Pkg91AnnexBLegacy01 (withItems)
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression)
open SvelteStatic.Pkg11Bindings01 (itemRefs)

/-- **class.shorthand, the early errors and warnings of the element**: in every component, mode,
    nesting and start tag, `class:name` and `class:name={name}` give the same diagnostics of the
    rules of the element, and the same key for duplicate names. -/
theorem class_shorthand_rules {d : Directive} (hk : d.kind = .class_) (hv : d.value = none) (e : Js)
    (sp : Span) (x : Ctx) (f : FragVisit) (ign : List String) (el : Element) (l r : List AttrItem)
    (hh : Hosts f.ancestors el) (D : Diagnostic) :
    (D ∈ x.elementDiags f ign (withItems el (l ++ .directive d :: r)) ↔
      D ∈ x.elementDiags f ign (withItems el
        (l ++ .directive (withValue d (.expression e false sp)) :: r))) ∧
    Ctx.attrKey (.directive d) = Ctx.attrKey (.directive (withValue d (.expression e false sp))) := by
  refine ⟨?_, rfl⟩
  rw [adds x f ign el l r (.directive (d := d) (.inr (.inl hk))) hh,
    adds x f ign el l r (.directive (d := withValue d (.expression e false sp)) (.inr (.inl hk))) hh]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | name h => exact .name (d := withValue d (.expression e false sp)) h
    | value _ h1 _ => rw [hv] at h1; cases h1
    | component h => exact .component (d := withValue d (.expression e false sp)) h
    | modifier h => rw [hk] at h; cases h
  · cases h with
    | name h => exact .name (d := d) h
    | value _ h1 h2 => cases h1; exact absurd ⟨e, sp, rfl⟩ h2
    | component h => exact .component (d := d) h
    | modifier h => rw [show (withValue d (.expression e false sp)).kind = d.kind from rfl, hk] at h; cases h

/-- **class.shorthand, the reference**: `class:name` contains one reference to `name`, and
    `class:name={name}` the same one, at the same position and in the same scope, so that both resolve
    to the same binding, or, for a name that starts with `$`, to the same store subscription; when the
    syntax oracle reads the name as an identifier reference. -/
theorem class_shorthand_reference (syn : JsSyntax) (v : FragVisit) (el : Element) (d : Directive)
    (he : .element el ∈ v.nodes) (hd : .directive d ∈ el.attributes) (hk : d.kind = .class_)
    (hv : d.value = none)
    (hr : syn.references (identJs d.name d.nameSpan) = [⟨d.name, d.nameSpan, .read, 0, false⟩]) :
    ∃ r ∈ nameRefs v, ∃ r', itemRefs syn v.env v.ancestors
        (.directive (withValue d (.expression (identJs d.name d.nameSpan) false d.nameSpan))) = [r'] ∧
      r.ref = r'.ref ∧ r.name = d.name ∧ r.occ.env = r'.occ.env ∧
      r.binding = resolve v.env d.name ∧ r'.binding = resolve v.env d.name := by
  refine ⟨⟨⟨d.name, d.nameSpan, .read, 0, false⟩,
    ⟨identJs d.name d.nameSpan, v.env, .template, .expression, v.ancestors⟩⟩, ?_,
    ⟨⟨d.name, d.nameSpan, .read, 0, false⟩,
      ⟨identJs d.name d.nameSpan, v.env, .template, .directive .class_ d.name, v.ancestors⟩⟩,
    ?_, rfl, rfl, rfl, rfl, rfl⟩
  · unfold nameRefs
    refine List.mem_flatMap.2 ⟨_, he, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hd, ?_⟩)⟩
    simp only [hk, hv]
    exact List.mem_singleton.2 rfl
  · simp only [itemRefs, attrFrags, withValue, hk, Option.elim_some, valueExprs, AttrValue.chunkList,
      List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil]
    show List.flatMap _ (if false = true then _ else _) = _
    simp only [Bool.false_eq_true, ite_false, List.flatMap_cons, List.flatMap_nil, hr,
      List.map_cons, List.map_nil, List.append_nil]

/-! ## class.modifiers -/

/-- The same item with other modifiers `g d` on a `class:` directive. -/
def withModifiers (g : Directive → List String) : AttrItem → AttrItem
  | .directive d => if d.kind = .class_ then .directive { d with modifiers := g d } else .directive d
  | i => i

theorem modifiers_same (C : RCtx V) (g : Directive → List String) :
    ∀ items : List AttrItem, SameTag C (items.map (withModifiers g)) items
  | [] => .nil
  | i :: is => by
    have ih := modifiers_same C g is
    rw [List.map_cons]
    cases i with
    | directive d =>
      by_cases h : d.kind = .class_
      · rw [show withModifiers g (.directive d) = _ from ite_eq_left h]
        exact .dir h h rfl (fun _ => rfl) ih
      · rw [show withModifiers g (.directive d) = .directive d from ite_eq_right h]
        exact .same _ ih
    | _ => exact .same _ ih

/-- **class.modifiers, "ignored"**: in every template, whatever modifiers `g` its `class:` directives
    get, mounting and any sequence of updates give the same instance. With `g := fun _ => []` the
    template is the one without modifiers. -/
theorem class_modifiers (X : SX V) (C : RCtx V) (g : Directive → List String) (ts : List TNode)
    (scs : List (Scope V)) : run X C (mapTs (withModifiers g) ts) scs = run X C ts scs :=
  run_map X C (modifiers_same C g) ts scs

/-- **class.modifiers, "ignored", the lowered start tag**: the modifiers of `class:` directives are not
    in the lowered start tag, through which alone `render`, `update` and the server model `ssr` read
    the `class:` directives of an element. -/
theorem class_modifiers_lowered (g : Directive → List String) (items : List AttrItem) :
    lowerAttrs (items.map (withModifiers g)) = lowerAttrs items := by
  induction items with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, lowerAttrs, lowerAttrs, ih]
    cases i with
    | directive d =>
      by_cases h : d.kind = .class_
      · rw [show withModifiers g (.directive d) = _ from ite_eq_left h]
        simp only [h]
      · rw [show withModifiers g (.directive d) = .directive d from ite_eq_right h]
    | _ => rfl

/-- **class.modifiers, "accepted"**: in every component, mode, nesting and start tag, the diagnostics
    of the rules of the element are the same for every list of modifiers of a `class:` directive;
    so are the fragments and references that the other rules read, and the key for duplicate names. -/
theorem class_modifiers_rules {d : Directive} (hk : d.kind = .class_) (ms : List String) :
    (∀ (x : Ctx) (f : FragVisit) (ign : List String) (el : Element) (l r : List AttrItem),
      Hosts f.ancestors el → ∀ D,
        (D ∈ x.elementDiags f ign (withItems el (l ++ .directive { d with modifiers := ms } :: r)) ↔
          D ∈ x.elementDiags f ign (withItems el (l ++ .directive d :: r)))) ∧
    (∀ env anc, attrFrags env anc (.directive { d with modifiers := ms }) = attrFrags env anc (.directive d)) ∧
    Ctx.attrKey (.directive { d with modifiers := ms }) = Ctx.attrKey (.directive d) ∧
    ∀ (f : FragVisit) (el : Element) (l r : List AttrItem),
      nameRefs { f with nodes := [.element (withItems el (l ++ .directive { d with modifiers := ms } :: r))] } =
        nameRefs { f with nodes := [.element (withItems el (l ++ .directive d :: r))] } := by
  have key : ∀ (syn : JsSyntax) (el : Element) (D : Diagnostic) (d d' : Directive), d.kind = .class_ →
      d'.name = d.name → d'.value = d.value → d'.span = d.span → d'.kind = d.kind →
      ItemError syn el (.directive d) D → ItemError syn el (.directive d') D := by
    intro syn el D d d' hk hn hv hs hk' h
    cases h with
    | name h => rw [← hs]; exact .name (hn.trans h)
    | value h h1 h2 => rw [← hs]; exact .value (hk' ▸ h) (hv.trans h1) h2
    | component h => rw [← hs]; exact .component h
    | modifier h => rw [hk] at h; cases h
  refine ⟨fun x f ign el l r hh D => ?_, fun env anc => rfl, rfl, fun f el l r => ?_⟩
  · rw [adds x f ign el l r (.directive (d := { d with modifiers := ms }) (.inr (.inl hk))) hh,
      adds x f ign el l r (.directive (d := d) (.inr (.inl hk))) hh]
    exact or_congr Iff.rfl
      ⟨key x.syn el D _ d hk rfl rfl rfl rfl, key x.syn el D d _ hk rfl rfl rfl rfl⟩
  · simp only [nameRefs, withItems, List.flatMap_append, List.flatMap_cons]

/-! ## Where the hypotheses come from -/

/-- **attr.duplicate for `class:` directives**: when `check` reports no `attribute_duplicate`, the
    `class:` directives of every element of the template have different names (`TagOK.distinct`),
    provided that at most one of them is named `this`, the name that attr.duplicate exempts. -/
theorem distinct_names (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hc : ∀ sp, diag .attribute_duplicate sp ∉ check syn st o c) {v : FragVisit} (hv : v ∈ fragVisits st c)
    {e : Element} (he : Node.element e ∈ v.nodes) (hthis : (classNames e.attributes).count "this" ≤ 1) :
    (classNames e.attributes).Nodup := by
  rw [List.Nodup, List.pairwise_iff_forall_sublist]
  intro a b hs hab
  subst hab
  have hne : (a != "this") = true := by
    rcases Classical.em (a = "this") with rfl | h
    · have h2 := hs.count_le "this"
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, ite_true] at h2
      omega
    · simpa using h
  replace hs : List.Sublist [a, a] ((classNames e.attributes).filter (· != "this")) := by
    have h2 := hs.filter (· != "this")
    simpa only [List.filter_cons, hne, ite_true, List.filter_nil] using h2
  have h1 : (classNames e.attributes).filter (· != "this") =
      ((e.attributes.filterMap Ctx.attrKey).filter (fun k => k.1 == 1)).map (·.2.1) := by
    generalize e.attributes = items
    induction items with
    | nil => rfl
    | cons i is ih =>
      have h0 : ∀ (k : Nat × String × Span) ks, k.1 ≠ 1 → (k :: ks).filter (fun k => k.1 == 1) =
          ks.filter (fun k => k.1 == 1) := fun k ks h => List.filter_cons_of_neg (by simpa using h)
      unfold classNames at ih ⊢
      rw [List.filterMap_cons, List.filterMap_cons]
      cases i with
      | «attribute» a =>
        by_cases hn : (a.name == "this") = true
        · simp only [Ctx.attrKey, hn, ite_true]; exact ih
        · simp only [Ctx.attrKey, hn, ite_false, Bool.false_eq_true]
          rw [h0 _ _ (by simp)]; exact ih
      | directive d =>
        cases hk : d.kind <;>
          simp only [Ctx.attrKey, hk, reduceCtorEq, ite_false, ite_true] <;>
          first
          | exact ih
          | (rw [h0 _ _ (by simp)]; exact ih)
          | (by_cases hn : (d.name == "this") = true
             · simp only [hn, ite_true]; rw [List.filter_cons_of_neg (by simpa using hn)]; exact ih
             · simp only [hn, ite_false, Bool.false_eq_true]
               rw [List.filter_cons_of_pos (by simpa using hn), List.filter_cons_of_pos (by rfl),
                 List.map_cons, ih])
          | (by_cases hn : (d.name == "this") = true
             · simp only [hn, ite_true]; exact ih
             · simp only [hn, ite_false, Bool.false_eq_true]
               rw [h0 _ _ (by simp)]; exact ih)
      | _ => exact ih
  rw [h1] at hs
  obtain ⟨ks, hks, he'⟩ := List.sublist_map_iff.mp hs
  match ks, he' with
  | [], he' => simp at he'
  | [_], he' => simp at he'
  | _ :: _ :: _ :: _, he' => simp at he'
  | [k1, k2], he' =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he'
    obtain ⟨l1, r1, hl, h2, h3⟩ : ∃ l1 r1, e.attributes.filterMap Ctx.attrKey = l1 ++ k2 :: r1 ∧ k1 ∈ l1 ∧
        k1.1 = k2.1 := by
      have hs2 : List.Sublist [k1, k2] (e.attributes.filterMap Ctx.attrKey) :=
        hks.trans List.filter_sublist
      have hk1 := (List.mem_filter.mp (hks.subset List.mem_cons_self)).2
      have hk2 := (List.mem_filter.mp (hks.subset (List.mem_cons_of_mem _ List.mem_cons_self))).2
      simp only [beq_iff_eq] at hk1 hk2
      obtain ⟨p, q, hpq, hp, hq⟩ := List.append_sublist_iff.mp (show List.Sublist ([k1] ++ [k2]) _ from hs2)
      obtain ⟨s, t, hst⟩ := List.append_of_mem (hq.subset List.mem_cons_self)
      refine ⟨p ++ s, t, by rw [hpq, hst, List.append_assoc], List.mem_append_left _ (hp.subset List.mem_cons_self), hk1.trans hk2.symm⟩
    obtain ⟨n1, m1, s1⟩ := k1
    obtain ⟨n2, m2, s2⟩ := k2
    dsimp only at he' h3
    obtain ⟨ha, hb⟩ := he'
    subst h3 ha hb
    exact hc s2 (check_attribute_duplicate syn st o c v hv e he hl h2)

end static

/-! ## class.name.verbatim -/

section syntax_
open SvelteSyntax Generated Build
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run)
open SvelteSyntax.Pkg14ElementDirectives02 (Dir PartChar dir_accepted directiveOf)

theorem partChar_valid {c : Nat} (h : PartChar c) :
    isAsciiWs (if h : c.isValidChar then Char.ofNatAux c h else '\uFFFD') = false := by
  have hw : ¬ _ := h.1.1
  split
  · rename_i hv
    cases hs : isAsciiWs (Char.ofNatAux c hv) with
    | false => rfl
    | true =>
      exfalso
      apply hw
      have hn : (Char.ofNatAux c hv).toNat = c := by simp [Char.ofNatAux, Char.toNat]
      simp only [isAsciiWs, Bool.or_eq_true, beq_iff_eq] at hs
      have : c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 ∨ c = 12 := by
        rcases hs with (((h | h) | h) | h) | h <;> rw [h] at hn <;> simp at hn <;> omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> constructor!
  · decide

/-- **class.name.verbatim, the syntax**: for every source text, wherever `ClassDirective` matches, the
    item of the start tag is a `class:` directive whose name is the text of the source from the end of
    `class:` to the first code point that is not one of `ClassDirectiveNamePart`: the same code
    points, with their case, `:`, `-` and `&amp;` as they are. The name has no white space, so a name
    that is not empty (class.name.missing) is a class name. -/
theorem verbatim_name (B : Build.Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty B.S X) {i j : Nat}
    {Γ Γ' : SvelteSyntax.Env} (hm : Match grammar B.S X (.ref NT.ClassDirective) i Γ (some (j, Γ'))) :
    ∃ n t, MatchT grammar B.S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [t])) ∧
      ∃ (h : Ok t) (d : Directive), attrItem B t h = some (.directive d) ∧ d.kind = .class_ ∧
        Run PartChar B.S (i + 6) n ∧ d.name = cpsToString (B.S.extract (i + 6) n).toList ∧
        ((∀ c ∈ B.S, c.isValidChar) → stringToCps d.name = (B.S.extract (i + 6) n).toList) ∧
        (d.name ≠ "" → ValidName d.name) := by
  obtain ⟨n, m, ms, vs, hhead, -, t, ht, hok, hv, hi⟩ := dir_accepted .class_ B X hX hm
  have hrun : Run PartChar B.S (i + 6) n := hhead.name
  refine ⟨n, t, ht, hok, _, hi, rfl, hrun, rfl, fun hc => ?_, fun hne => ⟨?_, ?_⟩⟩
  · refine cpsToString_ofValid (fun c hc' => hc c ?_)
    have hc' : c ∈ (B.S.extract (i + 6) n).toList := hc'
    obtain ⟨q, hq, h⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hc')
    rw [Array.getElem_extract] at h
    exact Array.mem_iff_getElem.mpr ⟨_, _, h⟩
  · intro h0
    exact hne (String.toList_inj.mp (by simpa using h0))
  · intro c hc
    have hc : c ∈ (cpsToString (B.S.extract (i + 6) n).toList).toList := hc
    unfold cpsToString at hc
    rw [String.toList_ofList, List.mem_map] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    refine partChar_valid ?_
    obtain ⟨q, hq, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hk)
    rw [Array.size_extract] at hq
    obtain ⟨c, h1, h2⟩ := hrun.2.1 (i + 6 + q) (by omega) (by omega)
    rw [Array.getElem_extract]
    rw [Array.getElem?_eq_some_iff] at h1
    obtain ⟨_, h1⟩ := h1
    rw [h1]; exact h2

/-- **class.name.verbatim**: for every source text, where a `ClassDirective` matches, the class that the
    directive toggles, on an element of any template that has it, after any steps, is the name as it
    is written: the class list contains the String of the code points of the source text between
    `class:` and the end of the name exactly when the condition is truthy. -/
theorem class_name_verbatim (B : Build.Ctx) (E : Ext) (hE : ExtSound External.mayBeEmpty B.S E) {i j : Nat}
    {Γ Γ' : SvelteSyntax.Env} (hm : Match grammar B.S E (.ref NT.ClassDirective) i Γ (some (j, Γ'))) :
    ∃ n t, MatchT grammar B.S E (.ref NT.StartTagItem) i Γ (some (j, Γ, [t])) ∧
      ∃ (h : Ok t) (d : Directive), attrItem B t h = some (.directive d) ∧ Run PartChar B.S (i + 6) n ∧
        ∀ {V : Type} {X : SX V} {C : RCtx V} {ts : List TNode} {scs : List (Scope V)} {sc : Scope V}
          {is : List (TInst V)} {h : Host V}, ClassLaws X C → (∀ p ∈ tagsL ts, TagOK p) →
          run X C ts (scs ++ [sc]) = .ok is → h ∈ hostsL ts is → .directive d ∈ h.items →
          ∃ v, C.eval sc (condition d) = .ok v ∧
            (cpsToString (B.S.extract (i + 6) n).toList ∈ h.classList ↔ C.truthy v = true) := by
  obtain ⟨n, t, h1, h2, d, h3, h4, h5, h6, -⟩ := verbatim_name B E hE hm
  refine ⟨n, t, h1, h2, d, h3, h5, fun HL hok hr hh hi => ?_⟩
  rw [← h6]
  exact class_truthy HL hok hr hh hi h4

end syntax_

end SvelteRender.Pkg14ElementDirectives03
