/-
  Annex D.6 (SvelteRender), work package 14-element-directives-04: the elements of a template with
  `style:` directives, mounted and then updated.

  The templates are elements and `<svelte:element>`s, nested to any depth, with any items in their
  start tags that `lowerAttrs` (the lowering that `render` runs) supports, and with spread
  attributes. `stepL` mounts a template (from no instance) or updates its instance in a new scope;
  each element keeps the state `StyleEl` of `Pkg14ElementDirectives04.lean`, and `setStyle` changes
  its inline style. The base comes from the function of `render` (`attrStep`) for an element without a
  spread attribute, and from ApplySpreadAttributes (`Unify.Spread.apply`) with the merged object of
  the update before for an element with one. The values of the directives are those of `dirValue`;
  `render` computes the same ones, except for an object whose String is empty (`renderValue_eq`).

  A step whose directive value is not a value of its property ends with an error of the model
  (`checked`): the specification leaves the result implementation-defined
  (sec-style-directive-invalid), so the theorems say nothing about it.

  `hosts` are the elements that an instance has, and `step_good` is the invariant: after any
  sequence of steps, the inline style of every element is that of StyleDeclarations for the values
  that its start tag has in the last scope (`startTag`, a function of the scope alone).
-/
import SvelteRender.Pkg14ElementDirectives04
import SvelteRender.UnifySpread
import SvelteRender.Lower
import SvelteRender.Semantics

namespace SvelteRender.Pkg14ElementDirectives04

open SvelteCore
open SvelteRender.Lower (avalOf lowerAttrs identJs)
open SvelteRender.Unify.Spread (SO EK ElS)
open SvelteRender.BindEventsExt.Markup (Obj oget ohas merge withRemoved lastOf)

variable {V : Type}

/-! ## The values of a start tag -/

/-- The `style:` directives of a lowered start tag, in source order, with their values and whether
    they have the modifier `important` (sec-style-directive-syntax). -/
def dirsOf (as : List RAttr) : List (String × AVal × Bool) :=
  as.filterMap fun a => match a with
    | .styleDir n v i => some (n, v, i)
    | _ => none

/-- Whether a directive value is absent (sec-style-directive-runtime): `undefined`, `null` or the empty
    String. An object that is converted to the empty String, such as `[]`, is not absent. -/
def absent (C : RCtx V) (v : V) : Bool := C.nullish v || C.string? v == some ""

/-- The value of a directive in the scope `sc` (sec-styledeclarations): EvaluateAttributeValue of it
    (style.text-value), none when it is absent (style.absent), and otherwise converted to a String
    (StyleDirectiveString). -/
def dirValue (C : RCtx V) (sc : Scope V) (a : AVal) : R V (Option String) := do
  let v ← attrValue C sc a
  if absent C v then pure none
  else do
    let s ← C.text v
    pure (some s)

/-- The value that `render` gives a directive (`attrStep`): that of `dirValue`, except that every value
    that is converted to the empty String is absent, also an object (`renderValue_eq`). -/
def renderValue (C : RCtx V) (sc : Scope V) (a : AVal) : R V (Option String) := do
  let v ← attrValue C sc a
  if C.nullish v then pure none
  else do
    let s ← C.text v
    pure (if s = "" then none else some s)

/-- The List of (CSS name, value, important) triples of the directives, with the values that `f`
    gives. -/
def evalWith (f : AVal → R V (Option String)) : List (String × AVal × Bool) → R V (List Dir)
  | [] => pure []
  | (n, a, i) :: ds => do
    let v ← f a
    let rest ← evalWith f ds
    pure ((cssName n, v, i) :: rest)

/-- The List of (CSS name, value, important) triples of the directives in the scope `sc`
    (sec-styledeclarations). -/
abbrev evalDirs (C : RCtx V) (sc : Scope V) (ds : List (String × AVal × Bool)) : R V (List Dir) :=
  evalWith (dirValue C sc) ds

/-- The base for a start tag without a spread attribute, and the triples of its directives, from the
    accumulator of `attrsOf`, the function with which `render` computes an element
    (sec-attribute-runtime-client); `dyn` is whether the element is a `<svelte:element>`. -/
def styleIn (C : RCtx V) (dyn : Bool) (sc : Scope V) (as : List RAttr) : R V (Option String × List Dir) := do
  let acc ← as.foldlM (attrStep C dyn sc) {}
  pure (acc.styleBase.join, acc.styleDirs.map (fun d => (cssName d.1, d.2)))

/-- What an element needs besides `RCtx`: for a spread attribute (sec-applyspreadattributes) the facts
    of values and of the element that ApplySpreadAttributes reads and the own enumerable properties of
    a value, in order (step 2.a); and what the model takes from CSS. -/
structure SX (V : Type) where
  O : SO V
  E : EK
  own : V → R V (List (String × V))
  css : Css

/-- The two oracles agree on the null that stands for a removed key (sec-applyspreadattributes
    step 3): it is nullish. -/
structure StyleLaws (X : SX V) (C : RCtx V) : Prop where
  null : C.nullish X.O.null = true

/-- Whether an item is a spread attribute (sec-spread-attributes). -/
def isSpread : AttrItem → Bool
  | .spread _ _ => true
  | _ => false

/-- The attributes and spread properties of a start tag with their values, in source order
    (sec-applyspreadattributes step 2). -/
def mergedItems (X : SX V) (C : RCtx V) (sc : Scope V) : List AttrItem → R V (List (String × V))
  | [] => pure []
  | .attribute a :: is => do
    let v ← attrValue C sc (avalOf a.value)
    let rest ← mergedItems X C sc is
    pure ((a.name, v) :: rest)
  | .spread e _ :: is => do
    let v ← C.eval sc e
    let ps ← X.own v
    let rest ← mergedItems X C sc is
    pure (ps ++ rest)
  | _ :: is => mergedItems X C sc is

/-- The `style` attribute value of the `style` property of an object, none without one
    (sec-style-attribute, attr.style.nullish). -/
def styleProp (C : RCtx V) (v : Option V) : R V (Option String) :=
  match v with
  | none => pure none
  | some v => styleBaseV C v

/-- The items of a start tag that `lowerAttrs` lowers: those that are not spread attributes. -/
def ownItems (items : List AttrItem) : List AttrItem := items.filter (fun i => !isSpread i)

/-- `lowerAttrs` in the monad of rendering (sec-annex-d-render-core). -/
def lowered (items : List AttrItem) : R V (List RAttr) :=
  match lowerAttrs (ownItems items) with
  | .ok as => .ok as
  | .error m => .error (.model m)

/-- The values of a start tag, or an error of the model when the value of a directive is not a value of
    its property (sec-style-directive-invalid). -/
def checked (css : Css) (u : Option String × List Dir) : R V (Option String × List Dir) :=
  if fitAll css u.2 then .ok u else .error (.model "a style: directive value that is not valid for its property")

/-- **The base and the triples of StyleDeclarations for a start tag, in the scope `sc`**
    (sec-style-directive-runtime): without a spread attribute the base is the `style` attribute, and
    with one the last `style` property in source order of the attributes and spread objects
    (attr.spread.merge, style.spread). -/
def startTag (X : SX V) (C : RCtx V) (dyn : Bool) (sc : Scope V) (items : List AttrItem) :
    R V (Option String × List Dir) := do
  let as ← lowered items
  if items.any isSpread then do
    let ps ← mergedItems X C sc items
    let ds ← evalDirs C sc (dirsOf as)
    let b ← styleProp C (lastOf ps "style")
    checked X.css (b, ds)
  else do
    let u ← styleIn C dyn sc as
    let ds ← evalDirs C sc (dirsOf as)
    checked X.css (u.1, ds)

/-! ## Elements and templates -/

/-- The state of an element between two runs of its effects: its inline style, and for an element with
    a spread attribute the merged object of the last run and what it changed
    (sec-applyspreadattributes). -/
structure ElSt (V : Type) where
  sty : StyleEl := {}
  attrs : ElS V := ElS.init
  merged : Obj V := []

/-- A new element (sec-instantiateregularelement, sec-createdynamicelement). -/
def fresh : ElSt V := {}

/-- One run of the effects that apply the start tag of an element (sec-style-directive-runtime,
    sec-attribute-runtime-client): on an element with a spread attribute the merged object is
    computed and applied (ApplySpreadAttributes with the previous merged object), and its `style`
    is the base; the inline style is then written or changed by `setStyle`. -/
def elStep (X : SX V) (C : RCtx V) (dyn : Bool) (sc : Scope V)
    (items : List AttrItem) (st : ElSt V) : R V (ElSt V) := do
  let as ← lowered items
  if items.any isSpread then do
    let ps ← mergedItems X C sc items
    let ds ← evalDirs C sc (dirsOf as)
    let r := Unify.Spread.apply X.O X.E st.attrs st.merged ps
    let b ← styleProp C (oget r.2 "style")
    let u ← checked X.css (b, ds)
    pure { sty := setStyle X.css st.sty u.1 u.2, attrs := r.1, merged := r.2 }
  else do
    let b ← styleIn C dyn sc as
    let ds ← evalDirs C sc (dirsOf as)
    let u ← checked X.css (b.1, ds)
    pure { st with sty := setStyle X.css st.sty u.1 u.2 }

/-- A template of elements (sec-instantiatefragment): a regular element with its namespace and tag
    name, or a `<svelte:element>` with its static namespace and tag expression; each with
    its start tag and its content. -/
inductive TNode where
  | el (ns : Ns) (tag : String) (items : List AttrItem) (kids : List TNode)
  | dyn (ns : Ns) (tag : Js) (items : List AttrItem) (kids : List TNode)

/-- The instance of a template node: an element, or a `<svelte:element>` with its current tag and
    element, or without one (svelte-element.falsy). -/
inductive TInst (V : Type) where
  | el (st : ElSt V) (kids : List (TInst V))
  | none
  | dyn (tag : String) (st : ElSt V) (kids : List (TInst V))

/-- The element and the content that a step of a regular element starts from: those of the instance,
    or a new element (markup.element.create). -/
def keptEl : Option (TInst V) → ElSt V × List (TInst V)
  | some (.el st ks) => (st, ks)
  | _ => (fresh, [])

/-- The element and the content that a step of a `<svelte:element>` with the tag `t` starts from:
    those of the instance while the tag is the same (svelte-element.tag-same), or a new element. -/
def keptDyn (t : String) : Option (TInst V) → ElSt V × List (TInst V)
  | some (.dyn t0 st ks) => if t0 = t then (st, ks) else (fresh, [])
  | _ => (fresh, [])

mutual
/-- Mount a node (`x` is none) or update its instance `x` (sec-instantiatefragment,
    sec-createsvelteelement): a regular element is kept; a `<svelte:element>` keeps its element
    while the tag is the same (svelte-element.tag-same), and creates one when it changes. -/
def stepN (X : SX V) (C : RCtx V) (sc : Scope V) : TNode → Option (TInst V) → R V (TInst V)
  | .el _ _ items kids, x => do
    let st ← elStep X C false sc items (keptEl x).1
    let ks ← stepL X C sc kids (keptEl x).2
    pure (.el st ks)
  | .dyn _ te items kids, x => do
    let v ← C.eval sc te
    if C.truthy v then
      match C.string? v with
      | some t => do
        let st ← elStep X C true sc items (keptDyn t x).1
        let ks ← stepL X C sc kids (keptDyn t x).2
        pure (.dyn t st ks)
      | none => throw (.model "svelte:element: the tag is not a String")
    else pure .none
/-- `stepN` for the nodes of a fragment, in order. -/
def stepL (X : SX V) (C : RCtx V) (sc : Scope V) : List TNode → List (TInst V) → R V (List (TInst V))
  | [], _ => pure []
  | t :: ts, xs => do
    let a ← stepN X C sc t xs.head?
    let rest ← stepL X C sc ts xs.tail
    pure (a :: rest)
end

/-- The instance after mounting the template in the first scope and updating it in the others, in
    order (sec-term-mount, style.update). -/
def run (X : SX V) (C : RCtx V) (ts : List TNode) (scs : List (Scope V)) : R V (List (TInst V)) :=
  scs.foldlM (fun is sc => stepL X C sc ts is) []

/-- An element of an instance, with its start tag. -/
structure Host (V : Type) where
  /-- whether it is the element of a `<svelte:element>` -/
  dyn : Bool
  items : List AttrItem
  st : ElSt V

/-- The value and the priority of a property in the inline style of an element, none if it is not set
    (style.set). -/
def Host.get (h : Host V) (n : String) : Option (String × Bool) := h.st.sty.get n

mutual
/-- The elements of the instance of a node, in document order. -/
def hostsN : TNode → TInst V → List (Host V)
  | .el _ _ items kids, .el st ks => ⟨false, items, st⟩ :: hostsL kids ks
  | .dyn _ _ items kids, .dyn _ st ks => ⟨true, items, st⟩ :: hostsL kids ks
  | _, _ => []
/-- The elements of the instance of a fragment, in document order. -/
def hostsL : List TNode → List (TInst V) → List (Host V)
  | t :: ts, x :: xs => hostsN t x ++ hostsL ts xs
  | _, _ => []
end

mutual
/-- The start tags of a template. -/
def tagsN : TNode → List (List AttrItem)
  | .el _ _ items kids | .dyn _ _ items kids => items :: tagsL kids
/-- The start tags of a fragment. -/
def tagsL : List TNode → List (List AttrItem)
  | [] => []
  | t :: ts => tagsN t ++ tagsL ts
end
/-- The `style:` directives of a start tag, in source order (sec-style-directive-syntax). -/
def styleDirs (items : List AttrItem) : List Directive :=
  items.filterMap fun i => match i with
    | .directive d => if d.kind = .style then some d else none
    | _ => none

/-- The CSS names of the `style:` directives of a start tag, in source order. -/
def cssNames (items : List AttrItem) : List String := (styleDirs items).map fun d => cssName d.name

/-- The value of a `style:` directive (sec-style-directive-syntax): the one that is written, or a
    reference to the identifier of its name (style.shorthand). -/
def valueOf (d : Directive) : AVal :=
  match d.value with
  | some v => avalOf v
  | none => .expr (identJs d.name d.nameSpan)

/-- Whether a `style:` directive has the modifier `important` (sec-style-directive-syntax). -/
def important (d : Directive) : Bool := d.modifiers.contains "important"

/-- The directives of a start tag with their values, in source order. -/
def written (items : List AttrItem) : List (String × AVal × Bool) :=
  (styleDirs items).map fun d => (d.name, valueOf d, important d)

/-! ## The values of a start tag, item by item -/

/-- The result of a computation that ends normally. -/
theorem bind_ok {α β : Type} {x : R V α} {f : α → R V β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem lowerAttrs_ok {i : AttrItem} {is : List AttrItem} {as : List RAttr}
    (h : lowerAttrs (i :: is) = .ok as) : ∃ tail, lowerAttrs is = .ok tail ∧
      (∀ d, i = .directive d → d.kind = .style →
        as = .styleDir d.name (valueOf d) (important d) :: tail) ∧
      ((∀ d, i = .directive d → d.kind ≠ .style) → dirsOf as = dirsOf tail) := by
  rw [lowerAttrs] at h
  cases ht : lowerAttrs is with
  | error m => rw [ht] at h; cases h
  | ok tail =>
    rw [ht] at h
    refine ⟨tail, rfl, ?_⟩
    simp only [bind, Except.bind] at h
    cases i with
    | «attribute» a =>
      dsimp only at h
      refine ⟨(fun d h' => by cases h'), fun _ => ?_⟩
      split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · split at h
          · split at h <;> cases h <;> rfl
          · cases h; rfl
    | directive d =>
      dsimp only at h
      cases hk : d.kind <;> simp only [hk] at h <;>
        first
        | cases h
          exact ⟨(fun d' hd' hk' => by cases hd'; first | rfl | (rw [hk] at hk'; cases hk')),
            fun hn => by first | rfl | exact absurd hk (hn d rfl)⟩
        | cases h
        | (split at h
           · cases h
             exact ⟨(fun d' hd' hk' => by cases hd'; rw [hk] at hk'; cases hk'), fun _ => rfl⟩
           · cases h)
    | attach e sp => cases h; exact ⟨(fun d h' => by cases h'), fun _ => rfl⟩
    | spread e sp => cases h

theorem lowerAttrs_dirs : ∀ {items : List AttrItem} {as : List RAttr}, lowerAttrs items = .ok as →
    dirsOf as = written items
  | [], as, h => by cases h; rfl
  | i :: is, as, h => by
    obtain ⟨tail, ht, h1, h2⟩ := lowerAttrs_ok h
    have ih := lowerAttrs_dirs ht
    by_cases hc : ∃ d, i = .directive d ∧ d.kind = .style
    · obtain ⟨d, rfl, hk⟩ := hc
      rw [h1 d rfl hk]
      simp only [written, styleDirs, List.filterMap_cons, hk, ite_true, List.map_cons]
      rw [dirsOf, List.filterMap_cons]
      exact congrArg _ ih
    · rw [h2 (fun d hd hk => hc ⟨d, hd, hk⟩), ih]
      unfold written styleDirs
      rw [List.filterMap_cons]
      cases i with
      | directive d => simp [show d.kind ≠ .style from fun hk => hc ⟨d, rfl, hk⟩]
      | _ => rfl

theorem styleDirs_own (items : List AttrItem) : styleDirs (ownItems items) = styleDirs items := by
  induction items with
  | nil => rfl
  | cons i is ih =>
    unfold ownItems styleDirs at *
    cases i <;> simp_all [isSpread, List.filterMap_cons]

theorem lowered_dirs {items : List AttrItem} {as : List RAttr} (h : lowered (V := V) items = .ok as) :
    dirsOf as = written items := by
  unfold lowered at h
  cases hl : lowerAttrs (ownItems items) with
  | error m => rw [hl] at h; cases h
  | ok as' => rw [hl] at h; cases h; rw [lowerAttrs_dirs hl, written, styleDirs_own]; rfl

theorem evalDirs_keys {f : AVal → R V (Option String)} : ∀ {ds : List (String × AVal × Bool)} {bs : List Dir},
    evalWith f ds = .ok bs → keys bs = ds.map (fun d => (cssName d.1, d.2.2))
  | [], bs, h => by cases h; rfl
  | (n, e, i) :: ds, bs, h => by
    obtain ⟨v, -, h⟩ := bind_ok h
    obtain ⟨rest, hr, h⟩ := bind_ok h
    cases h
    have := evalDirs_keys hr
    unfold keys at this ⊢
    rw [List.map_cons, List.map_cons, this]

/-- The triple of a directive in the list has the value of the directive. -/
theorem evalDirs_mem {C : RCtx V} {sc : Scope V} {n : String} {a : AVal} {i : Bool} :
    ∀ {ds : List (String × AVal × Bool)} {bs : List Dir}, evalDirs C sc ds = .ok bs → (n, a, i) ∈ ds →
      ∃ v, dirValue C sc a = .ok v ∧ (cssName n, v, i) ∈ bs
  | [], _, _, hm => by cases hm
  | (m, f, j) :: ds, bs, h, hm => by
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨rest, hr, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact ⟨v, hv, List.mem_cons_self⟩
    · obtain ⟨w, h1, h2⟩ := evalDirs_mem hr hm
      exact ⟨w, h1, List.mem_cons_of_mem _ h2⟩

/-- The value of a `style` attribute, the base of StyleDeclarations (sec-style-attribute); on a
    `<svelte:element>` (`dyn`) the value is evaluated first, so an attribute without a value is
    `true` (sec-applyspreadattributes step 2). -/
def attrBase (C : RCtx V) (dyn : Bool) (sc : Scope V) (v : AVal) : R V (Option String) :=
  if dyn then do
    let w ← attrValue C sc v
    styleBaseV C w
  else styleBase C sc v

theorem attrStep_base {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc acc' : AttrAcc V} {v : AVal}
    (h : attrStep C dyn sc acc (.styleAttr v) = .ok acc') :
    ∃ b, attrBase C dyn sc v = .ok b ∧ acc' = { acc with styleBase := some b } := by
  unfold attrStep at h
  cases dyn with
  | true =>
    simp only [ite_true] at h
    obtain ⟨w, h1, h⟩ := bind_ok h
    obtain ⟨b, h2, h⟩ := bind_ok h
    cases h
    exact ⟨b, by simp only [attrBase, h1]; exact h2, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b, h1, h⟩ := bind_ok h
    cases h
    exact ⟨b, h1, rfl⟩

/-- `render` gives a directive the value of `dirValue`, except for an object that is converted to the
    empty String. -/
theorem renderValue_eq {C : RCtx V} (hs : ∀ v, C.string? v = some "" → C.text v = .ok "") {sc : Scope V}
    {a : AVal} {r : Option String} (h : dirValue C sc a = .ok r) (hr : r ≠ some "") :
    renderValue C sc a = .ok r := by
  obtain ⟨v, hv, h⟩ := bind_ok h
  unfold renderValue
  rw [hv]
  simp only [bind, Except.bind]
  by_cases hn : C.nullish v = true
  · rw [ite_eq_left (by simp [absent, hn])] at h
    rw [ite_eq_left hn]; exact h
  · rw [ite_eq_right hn]
    by_cases he : C.string? v = some ""
    · rw [ite_eq_left (by simp [absent, he])] at h
      cases h
      rw [hs v he]; rfl
    · rw [ite_eq_right (by simp [absent, he, hn])] at h
      obtain ⟨s, h1, h⟩ := bind_ok h
      cases h
      rw [h1]
      show Except.ok (if s = "" then none else some s) = _
      rw [ite_eq_right (fun h0 => hr (by rw [h0]))]

theorem evalWith_eq {f g : AVal → R V (Option String)} : ∀ {ds : List (String × AVal × Bool)} {bs : List Dir},
    evalWith f ds = .ok bs → (∀ n a i, (n, a, i) ∈ ds → ∀ r, f a = .ok r → g a = .ok r) →
      evalWith g ds = .ok bs
  | [], _, h, _ => h
  | (n, a, i) :: ds, bs, h, hg => by
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨rest, hr, h⟩ := bind_ok h
    cases h
    have h1 := hg n a i List.mem_cons_self v hv
    have h2 := evalWith_eq hr fun n a i hm => hg n a i (List.mem_cons_of_mem _ hm)
    simp only [evalWith, h1, h2]; rfl

/-- **The triple that a `style:` directive adds to the accumulator of `render`** (style.set,
    style.absent, style.important): its name, its value as `renderValue` gives it, and its flag. -/
theorem attrStep_styleDir {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc acc' : AttrAcc V} {n : String}
    {a : AVal} {i : Bool} (h : attrStep C dyn sc acc (.styleDir n a i) = .ok acc') :
    ∃ v, renderValue C sc a = .ok v ∧ acc' = { acc with styleDirs := acc.styleDirs ++ [(n, v, i)] } := by
  unfold attrStep at h; dsimp only at h
  obtain ⟨v, hv, h⟩ := bind_ok h
  unfold renderValue
  rw [hv]
  simp only [bind, Except.bind]
  split at h
  · rename_i hn
    cases h
    rw [ite_eq_left hn]
    exact ⟨none, rfl, rfl⟩
  · rename_i hn
    obtain ⟨s, hs, h⟩ := bind_ok h
    cases h
    rw [ite_eq_right hn, hs]
    exact ⟨_, rfl, rfl⟩

/-- What one item of a start tag adds to the style of the accumulator of `attrsOf`. -/
theorem attrStep_style {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc acc' : AttrAcc V} {a : RAttr}
    (h : attrStep C dyn sc acc a = .ok acc') :
    ((∀ n v i, a ≠ .styleDir n v i) → acc'.styleDirs = acc.styleDirs) ∧
    ((∀ v, a ≠ .styleAttr v) → acc'.styleBase = acc.styleBase) := by
  cases a with
  | styleDir n v i =>
    obtain ⟨w, -, rfl⟩ := attrStep_styleDir h
    exact ⟨fun hn => absurd rfl (hn n v i), fun _ => rfl⟩
  | styleAttr v =>
    obtain ⟨w, -, rfl⟩ := attrStep_base h
    exact ⟨fun _ => rfl, fun hn => absurd rfl (hn v)⟩
  | attr n v =>
    unfold attrStep at h
    cases dyn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · obtain ⟨s, -, h⟩ := bind_ok h
      cases s <;> cases h <;> exact ⟨fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨w, -, h⟩ := bind_ok h
      obtain ⟨s, -, h⟩ := bind_ok h
      cases s <;> cases h <;> exact ⟨fun _ => rfl, fun _ => rfl⟩
  | classAttr v c =>
    unfold attrStep at h; dsimp only at h
    cases dyn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · obtain ⟨s, -, h⟩ := bind_ok h
      cases v <;> obtain ⟨w, -, h⟩ := bind_ok h <;> cases h <;> exact ⟨fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨s, -, h⟩ := bind_ok h
      obtain ⟨w, -, h⟩ := bind_ok h
      cases h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | classDir n e =>
    unfold attrStep at h; dsimp only at h
    obtain ⟨s, -, h⟩ := bind_ok h
    cases h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | event t e =>
    unfold attrStep at h; dsimp only at h
    obtain ⟨b, -, h⟩ := bind_ok h
    split at h <;> cases h <;> exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem fold_dirs {C : RCtx V} {dyn : Bool} {sc : Scope V} : ∀ {as : List RAttr} {acc acc' : AttrAcc V},
    as.foldlM (attrStep C dyn sc) acc = .ok acc' →
      ∃ ds, evalWith (renderValue C sc) (dirsOf as) = .ok ds ∧
        acc'.styleDirs.map (fun d => (cssName d.1, d.2)) = acc.styleDirs.map (fun d => (cssName d.1, d.2)) ++ ds
  | [], acc, acc', h => by cases h; exact ⟨[], rfl, by simp⟩
  | a :: as, acc, acc', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := bind_ok h
    obtain ⟨ds, h2, h3⟩ := fold_dirs h
    by_cases hc : ∃ n e i, a = .styleDir n e i
    · obtain ⟨n, e, i, rfl⟩ := hc
      obtain ⟨v, hv, rfl⟩ := attrStep_styleDir h1
      refine ⟨(cssName n, v, i) :: ds, ?_, by rw [h3]; simp⟩
      show evalWith _ ((n, e, i) :: dirsOf as) = _
      simp only [evalWith, hv, h2]; rfl
    · have hn : ∀ n e i, a ≠ .styleDir n e i := fun n e i he => hc ⟨n, e, i, he⟩
      refine ⟨ds, ?_, by rw [h3, (attrStep_style h1).1 hn]⟩
      have : dirsOf (a :: as) = dirsOf as := by
        unfold dirsOf
        rw [List.filterMap_cons]
        cases a with
        | styleDir n e i => exact absurd rfl (hn n e i)
        | _ => rfl
      rw [this]; exact h2

/-- The last `style` attribute of a lowered start tag. -/
def lastStyle : List RAttr → Option AVal
  | [] => none
  | a :: as => (lastStyle as).or (match a with
    | .styleAttr v => some v
    | _ => none)

theorem fold_base {C : RCtx V} {dyn : Bool} {sc : Scope V} : ∀ {as : List RAttr} {acc acc' : AttrAcc V},
    as.foldlM (attrStep C dyn sc) acc = .ok acc' → match lastStyle as with
      | none => acc'.styleBase = acc.styleBase
      | some v => ∃ b, attrBase C dyn sc v = .ok b ∧ acc'.styleBase = some b
  | [], acc, acc', h => by cases h; rfl
  | a :: as, acc, acc', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := bind_ok h
    have ih := fold_base h
    unfold lastStyle
    cases hl : lastStyle as with
    | some p => rw [hl] at ih; exact ih
    | none =>
      rw [hl] at ih
      dsimp only at ih
      by_cases hc : ∃ v, a = .styleAttr v
      · obtain ⟨v, rfl⟩ := hc
        obtain ⟨b, h2, rfl⟩ := attrStep_base h1
        exact ⟨b, h2, ih⟩
      · have hn : ∀ v, a ≠ .styleAttr v := fun v he => hc ⟨v, he⟩
        have := (attrStep_style h1).2 hn
        cases a with
        | styleAttr v => exact absurd rfl (hn v)
        | _ => exact ih.trans this

/-- The triples of `render` for a start tag without a spread attribute are those of its `style:`
    directives, in source order. -/
theorem styleIn_dirs {C : RCtx V} {dyn : Bool} {sc : Scope V} {as : List RAttr} {b : Option String}
    {ds : List Dir} (h : styleIn C dyn sc as = .ok (b, ds)) :
    evalWith (renderValue C sc) (dirsOf as) = .ok ds := by
  obtain ⟨acc, h1, h⟩ := bind_ok h
  obtain ⟨ds', h2, h3⟩ := fold_dirs h1
  cases h
  rw [h2, h3]
  rfl

theorem checked_ok {css : Css} {u w : Option String × List Dir} (h : checked (V := V) css u = .ok w) :
    w = u ∧ fitAll css u.2 = true := by
  unfold checked at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem startTag_dirs {X : SX V} {C : RCtx V} {dyn : Bool} {sc : Scope V} {items : List AttrItem}
    {b : Option String} {ds : List Dir} (h : startTag X C dyn sc items = .ok (b, ds)) :
    evalDirs C sc (written items) = .ok ds ∧ fitAll X.css ds = true := by
  obtain ⟨as, h1, h⟩ := bind_ok h
  rw [← lowered_dirs h1]
  split at h
  · obtain ⟨ps, -, h⟩ := bind_ok h
    obtain ⟨ds', h2, h⟩ := bind_ok h
    obtain ⟨b', -, h⟩ := bind_ok h
    obtain ⟨h3, h4⟩ := checked_ok h
    cases h3; exact ⟨h2, h4⟩
  · obtain ⟨u, -, h⟩ := bind_ok h
    obtain ⟨ds', h2, h⟩ := bind_ok h
    obtain ⟨h3, h4⟩ := checked_ok h
    cases h3; exact ⟨h2, h4⟩

/-- The names and priorities of the directives of a start tag do not depend on the scope. -/
def tagKeys (items : List AttrItem) : List (String × Bool) :=
  (written items).map (fun d => (cssName d.1, d.2.2))

theorem startTag_keys {X : SX V} {C : RCtx V} {dyn : Bool} {sc : Scope V} {items : List AttrItem}
    {b : Option String} {ds : List Dir} (h : startTag X C dyn sc items = .ok (b, ds)) :
    keys ds = tagKeys items := evalDirs_keys (startTag_dirs h).1

theorem tagKeys_names (items : List AttrItem) : (tagKeys items).map (·.1) = cssNames items := by
  unfold tagKeys written cssNames
  rw [List.map_map, List.map_map]; rfl

theorem startTag_names {X : SX V} {C : RCtx V} {dyn : Bool} {sc : Scope V} {items : List AttrItem}
    {b : Option String} {ds : List Dir} (h : startTag X C dyn sc items = .ok (b, ds)) :
    ds.map (·.1) = cssNames items := by
  rw [← keys_names, startTag_keys h, tagKeys_names]

/-! ## The merged object -/

/-- The `style` of the merged object after steps 1 to 4 of ApplySpreadAttributes gives the base of the
    last `style` in the source order of the attributes and spread properties, and no base when there
    is none, also when the previous merged object had one (style.spread, attr.spread.removed). -/
theorem apply_style {X : SX V} {C : RCtx V} (HL : StyleLaws X C) (s : ElS V) (prev : Obj V)
    (ps : List (String × V)) :
    styleProp C (oget (Unify.Spread.apply X.O X.E s prev ps).2 "style") = styleProp C (lastOf ps "style") := by
  have hv : ∀ o : Obj V, oget (Unify.Spread.step4 X.O o) "style" = oget o "style" := by
    intro o
    unfold Unify.Spread.step4
    cases oget o "class" with
    | none => rfl
    | some c =>
      dsimp only
      split
      · rw [BindEventsExt.Markup.oget_oset]; rfl
      · rfl
  rw [Unify.Spread.apply_snd, hv, Unify.Spread.oget_withRemoved, ← BindEventsExt.Markup.merge_last]
  split
  · rfl
  · rename_i hn
    rw [Unify.Spread.oget_none_of_not_has _ _ (by simpa using hn)]
    split
    · show styleBaseV C X.O.null = _
      unfold styleBaseV
      rw [HL.null]; rfl
    · rfl

/-! ## The invariant -/

/-- The state of an element before a step: it has just been created, or its inline style is that of
    earlier values of its directives. -/
def Was (X : SX V) (items : List AttrItem) (st : ElSt V) : Prop :=
  st.sty.cache = none ∨ ∃ b ds, Good X.css st.sty b ds ∧ keys ds = tagKeys items

/-- The inline style of an element is that of StyleDeclarations for the values of its start tag in the
    scope `sc` (style.set). -/
def Now (X : SX V) (C : RCtx V) (sc : Scope V) (h : Host V) : Prop :=
  ∃ b ds, startTag X C h.dyn sc h.items = .ok (b, ds) ∧ Good X.css h.st.sty b ds

/-- The base and directive values of a run are those of the start tag, whatever the state. -/
theorem elStep_eq {X : SX V} {C : RCtx V} (HL : StyleLaws X C) (dyn : Bool) (sc : Scope V)
    (items : List AttrItem) (st : ElSt V) :
    (elStep X C dyn sc items st).map (·.sty) =
      (startTag X C dyn sc items).map (fun u => setStyle X.css st.sty u.1 u.2) := by
  unfold elStep startTag
  cases lowered (V := V) items with
  | error m => rfl
  | ok as =>
    simp only [bind, Except.bind]
    split
    · cases mergedItems X C sc items with
      | error m => rfl
      | ok ps =>
        cases evalDirs C sc (dirsOf as) with
        | error m => rfl
        | ok ds =>
          simp only [apply_style HL]
          cases styleProp C (lastOf ps "style") with
          | error m => rfl
          | ok b => dsimp only; cases checked (V := V) X.css (b, ds) <;> rfl
    · cases styleIn C dyn sc as with
      | error m => rfl
      | ok u =>
        dsimp only
        cases evalDirs C sc (dirsOf as) with
        | error m => rfl
        | ok ds => dsimp only; cases checked (V := V) X.css (u.1, ds) <;> rfl

theorem elStep_ok {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {dyn : Bool} {sc : Scope V}
    {items : List AttrItem} {st st' : ElSt V} (h : elStep X C dyn sc items st = .ok st') :
    ∃ b ds, startTag X C dyn sc items = .ok (b, ds) ∧ st'.sty = setStyle X.css st.sty b ds := by
  have := elStep_eq HL dyn sc items st
  rw [h] at this
  cases hs : startTag X C dyn sc items with
  | error m => rw [hs] at this; cases this
  | ok u =>
    rw [hs] at this
    simp only [Except.map, Except.ok.injEq] at this
    exact ⟨u.1, u.2, rfl, this⟩

/-- One run brings an element to the values of its start tag in the scope of the run. The CSS names of
    its directives are different (with equal ones the result is implementation-defined,
    sec-style-directive-early-errors). -/
theorem elStep_now {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {dyn : Bool} {sc : Scope V}
    {items : List AttrItem} {st st' : ElSt V} (hok : (cssNames items).Nodup)
    (hw : Was X items st) (h : elStep X C dyn sc items st = .ok st') :
    Now X C sc ⟨dyn, items, st'⟩ := by
  obtain ⟨b, ds, hs, he⟩ := elStep_ok HL h
  refine ⟨b, ds, hs, ?_⟩
  show Good X.css st'.sty b ds
  rw [he]
  refine setStyle_good (by rw [startTag_names hs]; exact hok) (startTag_dirs hs).2 ?_
  rw [startTag_keys hs]; exact hw

theorem Now.was {X : SX V} {C : RCtx V} {sc : Scope V} {h : Host V} (hn : Now X C sc h) :
    Was X h.items h.st := by
  obtain ⟨b, ds, hs, hg⟩ := hn
  exact .inr ⟨b, ds, hg, startTag_keys hs⟩

theorem hostsL_nil (ts : List TNode) : hostsL (V := V) ts [] = [] := by cases ts <;> rfl

theorem kept_el {Q : Host V → Prop} (h0 : ∀ dyn items, Q ⟨dyn, items, fresh⟩)
    {ns : Ns} {tag : String} {items : List AttrItem} {kids : List TNode}
    {x : Option (TInst V)} (hq : ∀ y ∈ x, ∀ h ∈ hostsN (.el ns tag items kids) y, Q h) :
    Q ⟨false, items, (keptEl x).1⟩ ∧ ∀ h ∈ hostsL kids (keptEl x).2, Q h := by
  rcases x with _ | ⟨st, ks⟩ | _ | ⟨t, st, ks⟩ <;> unfold keptEl <;> dsimp only
  · exact ⟨h0 _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · exact ⟨hq _ rfl _ (by simp [hostsN]), fun z hz => hq _ rfl z (by simp [hostsN, hz])⟩
  · exact ⟨h0 _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · exact ⟨h0 _ _, by rw [hostsL_nil]; intro _ h; cases h⟩

theorem kept_dyn {Q : Host V → Prop} (h0 : ∀ dyn items, Q ⟨dyn, items, fresh⟩)
    {ns : Ns} {te : Js} {t : String} {items : List AttrItem} {kids : List TNode}
    {x : Option (TInst V)} (hq : ∀ y ∈ x, ∀ h ∈ hostsN (.dyn ns te items kids) y, Q h) :
    Q ⟨true, items, (keptDyn t x).1⟩ ∧ ∀ h ∈ hostsL kids (keptDyn t x).2, Q h := by
  rcases x with _ | ⟨st, ks⟩ | _ | ⟨t0, st, ks⟩ <;> unfold keptDyn <;> dsimp only
  · exact ⟨h0 _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · exact ⟨h0 _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · exact ⟨h0 _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · split
    · exact ⟨hq _ rfl _ (by simp [hostsN]), fun z hz => hq _ rfl z (by simp [hostsN, hz])⟩
    · exact ⟨h0 _ _, by rw [hostsL_nil]; intro _ h; cases h⟩

section
variable (X : SX V) (C : RCtx V) (sc : Scope V) {P Q : Host V → Prop} {T : List AttrItem → Prop}

mutual
/-- If every run of an element from a new element, or from one with `Q`, gives `P`, then a step gives
    every element `P`. -/
theorem stepN_hosts (h0 : ∀ dyn items, Q ⟨dyn, items, fresh⟩)
    (hs : ∀ dyn items st st', T items → Q ⟨dyn, items, st⟩ →
      elStep X C dyn sc items st = .ok st' → P ⟨dyn, items, st'⟩) :
    ∀ (t : TNode) (x : Option (TInst V)) (x' : TInst V), stepN X C sc t x = .ok x' →
      (∀ p ∈ tagsN t, T p) → (∀ y ∈ x, ∀ h ∈ hostsN t y, Q h) → ∀ h ∈ hostsN t x', P h
  | .el ns tag items kids, x, x', h, ht, hq => by
    rw [stepN] at h
    obtain ⟨st, h1, h⟩ := bind_ok h
    obtain ⟨ks, h2, h⟩ := bind_ok h
    cases h
    have hT : T items := ht _ (by simp [tagsN])
    have hK : ∀ p ∈ tagsL kids, T p := fun p hp => ht p (by simp [tagsN, hp])
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · refine hs _ _ _ _ hT ?_ h1
      exact (kept_el h0 hq).1
    · exact stepL_hosts h0 hs kids _ ks h2 hK (kept_el h0 hq).2 y hy
  | .dyn ns te items kids, x, x', h, ht, hq => by
    rw [stepN] at h
    obtain ⟨v, -, h⟩ := bind_ok h
    have hT : T items := ht _ (by simp [tagsN])
    have hK : ∀ p ∈ tagsL kids, T p := fun p hp => ht p (by simp [tagsN, hp])
    split at h
    · split at h
      · rename_i t _
        obtain ⟨st, h1, h⟩ := bind_ok h
        obtain ⟨ks, h2, h⟩ := bind_ok h
        cases h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · refine hs _ _ _ _ hT ?_ h1
          exact (kept_dyn h0 hq).1
        · exact stepL_hosts h0 hs kids _ ks h2 hK (kept_dyn h0 hq).2 y hy
      · cases h
    · cases h
      intro y hy; simp [hostsN] at hy
theorem stepL_hosts (h0 : ∀ dyn items, Q ⟨dyn, items, fresh⟩)
    (hs : ∀ dyn items st st', T items → Q ⟨dyn, items, st⟩ →
      elStep X C dyn sc items st = .ok st' → P ⟨dyn, items, st'⟩) :
    ∀ (ts : List TNode) (xs xs' : List (TInst V)), stepL X C sc ts xs = .ok xs' →
      (∀ p ∈ tagsL ts, T p) → (∀ h ∈ hostsL ts xs, Q h) → ∀ h ∈ hostsL ts xs', P h
  | [], xs, xs', h, _, _ => by cases h; intro y hy; simp [hostsL] at hy
  | t :: ts, xs, xs', h, ht, hq => by
    rw [stepL] at h
    obtain ⟨a, h1, h⟩ := bind_ok h
    obtain ⟨rest, h2, h⟩ := bind_ok h
    cases h
    intro y hy
    rw [hostsL, List.mem_append] at hy
    rcases hy with hy | hy
    · refine stepN_hosts h0 hs t _ a h1 (fun p hp => ht p (by simp [tagsL, hp])) ?_ y hy
      cases xs with
      | nil => intro z hz; cases hz
      | cons x xs => intro z hz w hw; cases hz; exact hq w (by simp [hostsL, hw])
    · refine stepL_hosts h0 hs ts _ rest h2 (fun p hp => ht p (by simp [tagsL, hp])) ?_ y hy
      cases xs with
      | nil => rw [List.tail_nil, hostsL_nil]; intro _ h; cases h
      | cons x xs => intro w hw; exact hq w (by simp [hostsL, show w ∈ hostsL ts xs from hw])
end
end

/-- **The invariant**: a step, from the instance after any sequence of earlier steps, brings every
    element to the values of its start tag in the new scope. -/
theorem run_snoc {X : SX V} {C : RCtx V} {ts : List TNode} {scs : List (Scope V)} {sc : Scope V}
    {is : List (TInst V)} (h : run X C ts (scs ++ [sc]) = .ok is) :
    ∃ js, run X C ts scs = .ok js ∧ stepL X C sc ts js = .ok is := by
  unfold run at h
  rw [List.foldlM_append] at h
  obtain ⟨js, h1, h⟩ := bind_ok h
  rw [List.foldlM_cons] at h
  obtain ⟨ks, h2, h⟩ := bind_ok h
  cases h
  exact ⟨js, h1, h2⟩

theorem run_was {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {ts : List TNode}
    (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup) (scs : List (Scope V)) : ∀ (js is : List (TInst V)),
    (∀ h ∈ hostsL ts js, Was X h.items h.st) →
    scs.foldlM (fun is sc => stepL X C sc ts is) js = .ok is → ∀ h ∈ hostsL ts is, Was X h.items h.st := by
  induction scs with
  | nil => intro js is hj h; cases h; exact hj
  | cons sc scs ih =>
    intro js is hj h
    rw [List.foldlM_cons] at h
    obtain ⟨ks, h1, h⟩ := bind_ok h
    refine ih ks is ?_ h
    exact stepL_hosts X C sc (P := fun h => Was X h.items h.st) (Q := fun h => Was X h.items h.st)
      (T := fun p => (cssNames p).Nodup) (fun _ _ => .inl rfl) (fun _ _ _ _ hT hw he => (elStep_now HL hT hw he).was)
      ts js ks h1 hok hj

theorem step_good {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {ts : List TNode}
    (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup) {scs : List (Scope V)} {sc : Scope V} {is : List (TInst V)}
    (h : run X C ts (scs ++ [sc]) = .ok is) : ∀ h ∈ hostsL ts is, Now X C sc h := by
  obtain ⟨js, h1, h2⟩ := run_snoc h
  refine stepL_hosts X C sc (Q := fun h => Was X h.items h.st) (T := fun p => (cssNames p).Nodup)
    (fun _ _ => .inl rfl) (fun _ _ _ _ hT hw he => elStep_now HL hT hw he) ts js is h2 hok ?_
  exact run_was HL hok scs [] js (by rw [hostsL_nil]; intro _ h; cases h) h1

end SvelteRender.Pkg14ElementDirectives04