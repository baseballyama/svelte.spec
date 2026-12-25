/-
  Annex D.5 (SvelteStatic), package 11-bindings-03: the table of the bindings
  (sec-bind-targets-table) as a relation, the attributes that the rules of
  sec-bind-targets-early-errors look at, and the proof that `XCtx.validateBindTarget`
  (ValidateBindTarget, sec-validatebindtarget) computes the relation `Violates` built from them.

  The table is stated by membership (`Restricts`, `NotOnWindow`, `OnAny`), not through `bindTable`,
  the function of the model; `table_on`, `table_anyBut` and `table_none` relate them. The attributes
  are stated on the list of items of the start tag (`First`, `Absent`), and their values by the
  chunks that they contain (`StaticText`, `Dynamic`).
-/
import SvelteStatic.CodesRules
import SvelteStatic.Pkg15Components02

namespace SvelteStatic.Pkg11Bindings03

open SvelteCore
open SvelteStatic.Pkg15Components02 (find_attribute)

/-! ## The table -/

/-- The rows of sec-bind-targets-table whose column "valid on" lists elements: the binding `n` is
    valid on the elements named in `l` only (bind.target.valid-elements). -/
inductive Restricts : String → List String → Prop where
  | value : Restricts "value" ["input", "textarea", "select"]
  | input {n : String} (h : n ∈ ["checked", "indeterminate", "group", "files"]) :
      Restricts n ["input"]
  | details : Restricts "open" ["details"]
  | media {n : String} (h : n ∈ ["currentTime", "paused", "volume", "muted", "playbackRate",
      "duration", "buffered", "seekable", "played", "seeking", "ended", "readyState"]) :
      Restricts n ["audio", "video"]
  | video {n : String} (h : n ∈ ["videoWidth", "videoHeight"]) : Restricts n ["video"]
  | img {n : String} (h : n ∈ ["naturalWidth", "naturalHeight"]) : Restricts n ["img"]
  | window {n : String} (h : n ∈ ["innerWidth", "innerHeight", "outerWidth", "outerHeight",
      "scrollX", "scrollY", "online", "devicePixelRatio"]) : Restricts n ["svelte:window"]
  | document {n : String} (h : n ∈ ["activeElement", "fullscreenElement", "pointerLockElement",
      "visibilityState"]) : Restricts n ["svelte:document"]

/-- The bindings of bind.target.contenteditable (sec-bind-contenteditable). -/
def Content (n : String) : Prop := n ∈ ["innerHTML", "innerText", "textContent"]

/-- The rows marked "any, not `svelte:window`, `svelte:document`" (bind.target.invalid-elements). -/
def NotOnWindow (n : String) : Prop :=
  Content n ∨ n ∈ ["clientWidth", "clientHeight", "offsetWidth", "offsetHeight", "contentRect",
    "contentBoxSize", "borderBoxSize", "devicePixelContentBoxSize"]

/-- The rows marked "any" without an exception (bind.target.general). -/
def OnAny (n : String) : Prop := n = "focused" ∨ n = "this"

/-- `n` is a binding name of the table (bind.target.unknown-name). -/
def BindingName (n : String) : Prop := (∃ l, Restricts n l) ∨ NotOnWindow n ∨ OnAny n

/-- The elements that the rows of `NotOnWindow` exclude (bind.target.invalid-elements). -/
def WindowOrDocument (en : String) : Prop := en = "svelte:window" ∨ en = "svelte:document"

instance (n : String) : Decidable (Content n) := inferInstanceAs (Decidable (n ∈ _))
instance (n : String) : Decidable (NotOnWindow n) := inferInstanceAs (Decidable (_ ∨ _))
instance (n : String) : Decidable (OnAny n) := inferInstanceAs (Decidable (_ ∨ _))
instance (n : String) : Decidable (WindowOrDocument n) := inferInstanceAs (Decidable (_ ∨ _))

/-- The table accepts the binding `n` on the element name `en` (sec-bind-targets-table): steps 2 to 4
    of ValidateBindTarget let it pass. -/
def TableAllows (n en : String) : Prop :=
  (∃ l, Restricts n l ∧ en ∈ l) ∨ (NotOnWindow n ∧ ¬ WindowOrDocument en) ∨ OnAny n

/-- The binding names of the table (sec-bind-targets-table). -/
def names : List String :=
  ["value", "checked", "indeterminate", "group", "files", "innerHTML", "innerText", "textContent",
    "open", "focused", "clientWidth", "clientHeight", "offsetWidth", "offsetHeight", "contentRect",
    "contentBoxSize", "borderBoxSize", "devicePixelContentBoxSize", "currentTime", "paused", "volume",
    "muted", "playbackRate", "duration", "buffered", "seekable", "played", "seeking", "ended",
    "readyState", "videoWidth", "videoHeight", "naturalWidth", "naturalHeight", "innerWidth",
    "innerHeight", "outerWidth", "outerHeight", "scrollX", "scrollY", "online", "devicePixelRatio",
    "activeElement", "fullscreenElement", "pointerLockElement", "visibilityState", "this"]

/-- A row of the relation is what `bindTable` gives (sec-bind-targets-table). -/
theorem restricts_table {n : String} {l : List String} (h : Restricts n l) :
    bindTable n = some (.on l) := by
  cases h with
  | value | details => rfl
  | input h | media h | video h | img h | window h | document h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    first
      | (rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl)
      | (rcases h with h | h | h | h | h | h | h | h <;> subst h <;> rfl)
      | (rcases h with h | h | h | h <;> subst h <;> rfl)
      | (rcases h with h | h <;> subst h <;> rfl)

theorem bindingName_iff (n : String) : BindingName n ↔ n ∈ names := by
  constructor
  · rintro (⟨l, h⟩ | h | h)
    · cases h with
      | value | details => decide
      | input h => exact (by decide : ∀ x ∈ _, x ∈ names) n h
      | media h => exact (by decide : ∀ x ∈ _, x ∈ names) n h
      | video h => exact (by decide : ∀ x ∈ _, x ∈ names) n h
      | img h => exact (by decide : ∀ x ∈ _, x ∈ names) n h
      | window h => exact (by decide : ∀ x ∈ _, x ∈ names) n h
      | document h => exact (by decide : ∀ x ∈ _, x ∈ names) n h
    · rcases h with h | h
      · exact (by decide : ∀ x ∈ _, x ∈ names) n h
      · exact (by decide : ∀ x ∈ _, x ∈ names) n h
    · rcases h with rfl | rfl <;> decide
  · intro h
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | h
    · exact .inl ⟨_, .value⟩
    rcases h with h | h | h | h | h
    iterate 4 exact .inl ⟨_, .input (by simp [h])⟩
    rcases h with h | h | h | h
    iterate 3 exact .inr (.inl (.inl (by simp [Content, h])))
    rcases h with rfl | h
    · exact .inl ⟨_, .details⟩
    rcases h with h | h
    · exact .inr (.inr (.inl h))
    rcases h with h | h | h | h | h | h | h | h | h
    iterate 8 exact .inr (.inl (.inr (by simp [h])))
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
    iterate 12 exact .inl ⟨_, .media (by simp [h])⟩
    rcases h with h | h | h
    iterate 2 exact .inl ⟨_, .video (by simp [h])⟩
    rcases h with h | h | h
    iterate 2 exact .inl ⟨_, .img (by simp [h])⟩
    rcases h with h | h | h | h | h | h | h | h | h
    iterate 8 exact .inl ⟨_, .window (by simp [h])⟩
    rcases h with h | h | h | h | h
    iterate 4 exact .inl ⟨_, .document (by simp [h])⟩
    exact .inr (.inr (.inr h))

/-- What `bindTable` says of the name `n`, in terms of the rows (sec-bind-targets-table). -/
theorem table_cases (n : String) :
    (∃ l, bindTable n = some (.on l) ∧ Restricts n l ∧ ¬ NotOnWindow n ∧ ¬ OnAny n) ∨
    (bindTable n = some (.anyBut ["svelte:window", "svelte:document"]) ∧ NotOnWindow n ∧
      (∀ l, ¬ Restricts n l) ∧ ¬ OnAny n) ∨
    (bindTable n = some (.anyBut []) ∧ OnAny n ∧ (∀ l, ¬ Restricts n l) ∧ ¬ NotOnWindow n) ∨
    (bindTable n = none ∧ ¬ BindingName n) := by
  by_cases h : n ∈ names
  · have nr : ∀ {m : String} {x : List String}, bindTable m = some (.anyBut x) →
        ∀ l, ¬ Restricts m l := by
      intro m x hm l hr
      rw [restricts_table hr] at hm; cases hm
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | h
    · exact .inl ⟨_, rfl, .value, by decide, by decide⟩
    rcases h with h | h | h | h | h
    iterate 4 subst h; exact .inl ⟨_, rfl, .input (by decide), by decide, by decide⟩
    rcases h with h | h | h | h
    iterate 3 subst h; exact .inr (.inl ⟨rfl, .inl (by decide), nr rfl, by decide⟩)
    rcases h with rfl | h
    · exact .inl ⟨_, rfl, .details, by decide, by decide⟩
    rcases h with rfl | h
    · exact .inr (.inr (.inl ⟨rfl, .inl rfl, nr rfl, by decide⟩))
    rcases h with h | h | h | h | h | h | h | h | h
    iterate 8 subst h; exact .inr (.inl ⟨rfl, .inr (by decide), nr rfl, by decide⟩)
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
    iterate 12 subst h; exact .inl ⟨_, rfl, .media (by decide), by decide, by decide⟩
    rcases h with h | h | h
    iterate 2 subst h; exact .inl ⟨_, rfl, .video (by decide), by decide, by decide⟩
    rcases h with h | h | h
    iterate 2 subst h; exact .inl ⟨_, rfl, .img (by decide), by decide, by decide⟩
    rcases h with h | h | h | h | h | h | h | h | h
    iterate 8 subst h; exact .inl ⟨_, rfl, .window (by decide), by decide, by decide⟩
    rcases h with h | h | h | h | h
    iterate 4 subst h; exact .inl ⟨_, rfl, .document (by decide), by decide, by decide⟩
    subst h
    exact .inr (.inr (.inl ⟨rfl, .inr (by decide), nr rfl, by decide⟩))
  · refine .inr (.inr (.inr ⟨?_, fun h' => h ((bindingName_iff n).mp h')⟩))
    unfold bindTable
    split <;> first | rfl | exact absurd (by decide) h

/-- A name has at most one row (sec-bind-targets-table). -/
theorem restricts_unique {n : String} {l l' : List String} (h : Restricts n l)
    (h' : Restricts n l') : l = l' := by
  have := (restricts_table h).symm.trans (restricts_table h')
  cases this; rfl

/-! ## The attributes -/

/-- `a` is the attribute named `n` of a start tag: the first item of the list that is an attribute
    with exactly this name (bind.target.attribute-names). Directives, spread attributes and
    attachments before it do not count. (A second attribute of the same name is an error of its own,
    attr.duplicate.) -/
def First (items : List AttrItem) (n : String) (a : Attribute) : Prop :=
  ∃ l r, items = l ++ .attribute a :: r ∧ a.name = n ∧ ∀ a', .attribute a' ∈ l → a'.name ≠ n

/-- The start tag has no attribute named `n` (bind.target.attribute-names). -/
def Absent (items : List AttrItem) (n : String) : Prop := ∀ a, .attribute a ∈ items → a.name ≠ n

/-- The value `v` is static text, a value without expression tags, whose text is `t`
    (sec-bind-targets-early-errors). A valueless attribute is not static text. -/
def StaticText (v : AttrValue) (t : String) : Prop :=
  ∃ q, ∃ ts : List (String × String × Span),
    v = .chunks q (ts.map fun x => .text x.1 x.2.1 x.2.2) ∧ t = String.join (ts.map (·.2.1))

/-- The value contains an expression tag, so it is neither static text nor absent
    (sec-bind-targets-early-errors): `{x}`, `"{x}"`, `"a{x}"`, or an attribute shorthand. -/
def Dynamic (v : AttrValue) : Prop := ∃ e sp, Chunk.expression e sp ∈ v.chunkList

theorem all_text (q : Quote) (cs : List Chunk) :
    XCtx.isStaticText (.chunks q cs) = true ↔
      ∃ ts : List (String × String × Span), cs = ts.map fun x => .text x.1 x.2.1 x.2.2 := by
  unfold XCtx.isStaticText
  dsimp only
  induction cs with
  | nil => simp
  | cons ch cs ih =>
    rw [List.all_cons, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, ts, rfl⟩
      cases ch with
      | text r d s => exact ⟨(r, d, s) :: ts, rfl⟩
      | expression => cases h
    · rintro ⟨ts, h⟩
      cases ts with
      | nil => cases h
      | cons x ts => cases h; exact ⟨rfl, ts, rfl⟩

theorem text_of_map (ts : List (String × String × Span)) :
    (ts.map fun x => Chunk.text x.1 x.2.1 x.2.2).filterMap
      (fun | .text _ d _ => some d | _ => none) = ts.map (·.2.1) := by
  induction ts with
  | nil => rfl
  | cons x ts ih => simpa using ih

/-- A value is valueless, or static text with one text, or contains an expression tag; the three
    exclude each other (sec-bind-targets-early-errors). -/
theorem value_cases (v : AttrValue) :
    (v = .boolean ∧ XCtx.isStaticText v = false ∧ (∀ t, ¬ StaticText v t) ∧ ¬ Dynamic v) ∨
    (∃ t, StaticText v t ∧ XCtx.isStaticText v = true ∧ Ctx.valueText? v = some t ∧
      (∀ t', StaticText v t' → t' = t) ∧ ¬ Dynamic v ∧ (v == AttrValue.boolean) = false) ∨
    (Dynamic v ∧ XCtx.isStaticText v = false ∧ (∀ t, ¬ StaticText v t) ∧
      (v == AttrValue.boolean) = false) := by
  cases v with
  | boolean =>
    refine .inl ⟨rfl, rfl, ?_, ?_⟩
    · rintro t ⟨_, _, h, _⟩; cases h
    · rintro ⟨_, _, h⟩; cases h
  | expression e s sp =>
    refine .inr (.inr ⟨⟨e, sp, List.mem_singleton.mpr rfl⟩, rfl, ?_, rfl⟩)
    rintro t ⟨_, _, h, _⟩; cases h
  | chunks q cs =>
    by_cases h : XCtx.isStaticText (.chunks q cs) = true
    · obtain ⟨ts, rfl⟩ := (all_text q cs).mp h
      have ht : Ctx.valueText? (.chunks q (ts.map fun x => .text x.1 x.2.1 x.2.2)) =
          some (String.join (ts.map (·.2.1))) := by
        simp [Ctx.valueText?, List.all_map, List.filterMap_map, Function.comp_def]
      refine .inr (.inl ⟨_, ⟨q, ts, rfl, rfl⟩, h, ht, ?_, ?_, rfl⟩)
      · rintro t' ⟨q', ts', h', rfl⟩
        injection h' with _ h'
        rw [← text_of_map ts, ← text_of_map ts', h']
      · rintro ⟨e, sp, h'⟩
        obtain ⟨x, _, h'⟩ := List.mem_map.mp h'
        cases h'
    · refine .inr (.inr ⟨?_, Bool.eq_false_iff.mpr h, ?_, rfl⟩)
      · refine Classical.byContradiction fun hn => h ?_
        unfold XCtx.isStaticText
        refine List.all_eq_true.mpr fun ch hc => ?_
        cases ch with
        | text => rfl
        | expression e sp => exact (hn ⟨e, sp, hc⟩).elim
      · rintro t ⟨q', ts, h', _⟩
        injection h' with _ h'
        exact h ((all_text q cs).mpr ⟨ts, h'⟩)

/-- The lookup of ValidateBindTarget finds the attribute of `First`, or there is none
    (bind.target.attribute-names). -/
theorem attr_cases (e : Element) (n : String) :
    ((XCtx.plainAttrs e).find? (·.name == n) = none ∧ Absent e.attributes n ∧
      ∀ a, ¬ First e.attributes n a) ∨
    ∃ a, (XCtx.plainAttrs e).find? (·.name == n) = some a ∧ First e.attributes n a ∧
      (∀ a', First e.attributes n a' → a' = a) ∧ ¬ Absent e.attributes n := by
  have key : ∀ a, (XCtx.plainAttrs e).find? (·.name == n) = some a ↔ First e.attributes n a := by
    intro a
    refine (find_attribute (·.name == n) a e.attributes).trans ?_
    unfold First
    simp only [beq_iff_eq, beq_eq_false_iff_ne]
  cases h : (XCtx.plainAttrs e).find? (·.name == n) with
  | none =>
    refine .inl ⟨rfl, fun a ha hn => ?_, fun a ha => ?_⟩
    · exact (List.find?_eq_none.mp h) a (Pkg15Components02.mem_attrs.mpr ha) (beq_iff_eq.mpr hn)
    · rw [(key a).mpr ha] at h; cases h
  | some a =>
    have ha := (key a).mp h
    refine .inr ⟨a, rfl, ha, fun a' ha' => ?_, fun hn => ?_⟩
    · have := (key a').mpr ha'; rw [h] at this; cases this; rfl
    · obtain ⟨l, r, he, hn', _⟩ := ha
      exact hn a (he ▸ by simp) hn'

/-! ## The rules -/

/-- bind.target.input-type: the element is an `input` with a `type` attribute that has no value, or
    whose value is not static text while the binding is not `value`. `this` is not concerned. -/
def BadType (n en : String) (items : List AttrItem) : Prop :=
  en = "input" ∧ n ≠ "this" ∧
    ∃ a, First items "type" a ∧ (a.value = .boolean ∨ (Dynamic a.value ∧ n ≠ "value"))

/-- bind.target.checked-type, bind.target.files-type: there is no `type` attribute, or it is static
    text other than `want`, compared case-sensitively. -/
def OtherType (items : List AttrItem) (want : String) : Prop :=
  Absent items "type" ∨ ∃ a t, First items "type" a ∧ StaticText a.value t ∧ t ≠ want

/-- bind.target.select-multiple: the element is a `select` whose `multiple` attribute has a value
    with an expression tag. `this` is not concerned. -/
def BadMultiple (n en : String) (items : List AttrItem) : Prop :=
  en = "select" ∧ n ≠ "this" ∧ ∃ a, First items "multiple" a ∧ Dynamic a.value

/-- **The rules of sec-bind-targets-early-errors**: a `bind:` directive with the binding name `n` on a
    bound element with the element name `en` and the items `items` in its start tag gives the error
    `k`. The rule for the `contenteditable` attribute comes after those for `type` and `multiple`
    (steps 5, 6 and 8 of ValidateBindTarget); no other two rules apply to the same directive. -/
inductive Violates (n en : String) (items : List AttrItem) : XCode → Prop where
  /-- bind.target.unknown-name -/
  | unknown (h : ¬ BindingName n) : Violates n en items .bind_invalid_name
  /-- bind.target.valid-elements -/
  | restricted {l : List String} (h : Restricts n l) (he : en ∉ l) :
      Violates n en items .bind_invalid_target
  /-- bind.target.invalid-elements -/
  | excluded (h : NotOnWindow n) (he : WindowOrDocument en) : Violates n en items .bind_invalid_name
  /-- bind.target.input-type -/
  | type (h : TableAllows n en) (ht : BadType n en items) : Violates n en items .attribute_invalid_type
  /-- bind.target.checked-type -/
  | checked (h : n = "checked") (he : en = "input") (ht : OtherType items "checkbox") :
      Violates n en items .bind_invalid_target
  /-- bind.target.files-type -/
  | files (h : n = "files") (he : en = "input") (ht : OtherType items "file") :
      Violates n en items .bind_invalid_target
  /-- bind.target.select-multiple -/
  | multiple (h : TableAllows n en) (hm : BadMultiple n en items) :
      Violates n en items .attribute_invalid_multiple
  /-- bind.target.svg-offset-width -/
  | offsetWidth (h : n = "offsetWidth") (he : en ∈ svgElementNames) :
      Violates n en items .bind_invalid_target
  /-- bind.target.contenteditable, no attribute -/
  | missing (h : Content n) (he : ¬ WindowOrDocument en) (h5 : ¬ BadType n en items)
      (h6 : ¬ BadMultiple n en items) (ha : Absent items "contenteditable") :
      Violates n en items .attribute_contenteditable_missing
  /-- bind.target.contenteditable, a value with an expression tag -/
  | dynamic (h : Content n) (he : ¬ WindowOrDocument en) (h5 : ¬ BadType n en items)
      (h6 : ¬ BadMultiple n en items) {a : Attribute} (ha : First items "contenteditable" a)
      (hv : Dynamic a.value) : Violates n en items .attribute_contenteditable_dynamic

end SvelteStatic.Pkg11Bindings03
