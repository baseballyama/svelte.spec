/-
  Annex D.6 (SvelteRender), work package 14-element-directives-03: the elements of a template with
  `class:` directives, mounted and then updated.

  The templates are elements and `<svelte:element>`s, nested to any depth, with any items in their
  start tags (`lowered_ok`): the items that `lowerAttrs` (the lowering that `render` runs) does not
  support and that say nothing about the class (`on:`, `let:`, bindings of other properties) are
  left out, and spread attributes are applied here. `stepL` mounts a template (from no instance) or updates its instance in a new scope;
  each element keeps the state `ClassEl` of `Pkg14ElementDirectives03.lean`, and `setClass` changes
  its class. The class value and the values of the directives come from the functions of `render`
  (`attrStep`) for an element without a spread attribute, and from ApplySpreadAttributes
  (`Unify.Spread.apply`) with the merged object of the update before for an element with one.

  `hosts` are the elements that an instance has, and `step_good` is the invariant: after any
  sequence of steps, the class list of every element is ClassTokenSet of the values that its start
  tag has in the last scope (`startTag`, a function of the scope alone).
-/
import SvelteRender.Pkg14ElementDirectives03
import SvelteRender.UnifySpread
import SvelteRender.Lower
import SvelteRender.Semantics

namespace SvelteRender.Pkg14ElementDirectives03

open SvelteCore
open SvelteRender.Lower (avalOf lowerAttrs identJs)
open SvelteRender.Unify.Spread (SO EK ElS)
open SvelteRender.BindEventsExt.Markup (Obj oget ohas merge withRemoved lastOf)

variable {V : Type}

/-! ## The values of a start tag -/

/-- The `class:` directives of a lowered start tag, in source order, with their condition
    expressions (sec-class-directive-syntax). -/
def dirsOf (as : List RAttr) : List (String × Js) :=
  as.filterMap fun a => match a with
    | .classDir n e => some (n, e)
    | _ => none

/-- The values of the conditions in the scope `sc`, as Booleans (class.truthy: ToBoolean). -/
def evalDirs (C : RCtx V) (sc : Scope V) : List (String × Js) → R V (List (String × Bool))
  | [] => pure []
  | (n, e) :: ds => do
    let v ← C.eval sc e
    let rest ← evalDirs C sc ds
    pure ((n, C.truthy v) :: rest)

/-- The base and the directive values of ClassTokenSet for a start tag without a spread attribute,
    from the accumulator of `attrsOf`, the function with which `render` computes an element
    (sec-attribute-runtime-client); `dyn` is whether the element is a `<svelte:element>`. -/
def classIn (C : RCtx V) (dyn : Bool) (sc : Scope V) (as : List RAttr) :
    R V (Option String × List (String × Bool)) := do
  let acc ← as.foldlM (attrStep C dyn sc) {}
  pure (if acc.classDirs.isEmpty then acc.classBase.join else acc.classDirBase.join, acc.classDirs)

/-- What an element with a spread attribute needs besides `RCtx` (sec-applyspreadattributes): the
    facts of values and of the element that ApplySpreadAttributes reads, and the own enumerable
    properties of a value, in order (step 2.a). -/
structure SX (V : Type) where
  O : SO V
  E : EK
  own : V → R V (List (String × V))

/-- The two oracles agree on ToClassAttribute(ToClassValue(v)) (sec-toclassvalue): the null that
    stands for a removed key has no class, and a value that ToClassValue has already converted has
    the class of the value. -/
structure ClassLaws (X : SX V) (C : RCtx V) : Prop where
  null : C.classOf true X.O.null = .ok none
  value : ∀ v, X.O.truthy v = true → C.classOf true (X.O.classValue v) = C.classOf true v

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

/-- ToClassAttribute(ToClassValue(v)) of the `class` property of an object, none without one
    (sec-toclassattribute, attr.class.spread). -/
def classProp (C : RCtx V) (v : Option V) : R V (Option String) :=
  match v with
  | none => pure none
  | some v => C.classOf true v

/-- Whether `lowerAttrs` lowers an item: not a spread attribute (`mergedItems` reads it), and not a
    directive outside that model, none of which changes the class: `on:`, `let:`, and the bindings
    of other properties than `value` and `checked`. -/
def isLowered : AttrItem → Bool
  | .spread _ _ => false
  | .directive d => match d.kind with
    | .on | .let_ => false
    | .bind => d.name == "value" || d.name == "checked"
    | _ => true
  | _ => true

/-- The items of a start tag that `lowerAttrs` lowers. -/
def ownItems (items : List AttrItem) : List AttrItem := items.filter isLowered

/-- `lowerAttrs` in the monad of rendering (sec-annex-d-render-core). -/
def lowered (items : List AttrItem) : R V (List RAttr) :=
  match lowerAttrs (ownItems items) with
  | .ok as => .ok as
  | .error m => .error (.model m)

/-- **The base and the directive values of ClassTokenSet for a start tag, in the scope `sc`**
    (sec-class-directive-runtime): without a spread attribute the `class` attribute, and with one
    the last `class` property in source order of the attributes and spread objects
    (attr.spread.merge), converted with ToClassValue (class.spread). -/
def startTag (X : SX V) (C : RCtx V) (dyn : Bool) (sc : Scope V) (items : List AttrItem) :
    R V (Option String × List (String × Bool)) := do
  let as ← lowered items
  if items.any isSpread then do
    let ps ← mergedItems X C sc items
    let ds ← evalDirs C sc (dirsOf as)
    let b ← classProp C (lastOf ps "class")
    pure (b, ds)
  else classIn C dyn sc as

/-! ## Elements and templates -/

/-- The state of an element between two runs of its effects: its class, and for an element with a
    spread attribute the merged object of the last run and what it changed
    (sec-applyspreadattributes). -/
structure ElSt (V : Type) where
  cls : ClassEl
  attrs : ElS V := ElS.init
  merged : Obj V := []

/-- A new element (sec-instantiateregularelement, sec-createdynamicelement). -/
def fresh (ns : Ns) : ElSt V := { cls := { ns := ns } }

/-- One run of the effects that apply the start tag of an element (sec-class-directive-runtime,
    sec-attribute-runtime-client): on an element with a spread attribute the merged object is
    computed and applied (ApplySpreadAttributes with the previous merged object), and its `class`
    is the class value; the class is then written or toggled by `setClass`. -/
def elStep (X : SX V) (C : RCtx V) (dyn : Bool) (sc : Scope V) (hash : Option String)
    (items : List AttrItem) (st : ElSt V) : R V (ElSt V) := do
  let as ← lowered items
  if items.any isSpread then do
    let ps ← mergedItems X C sc items
    let ds ← evalDirs C sc (dirsOf as)
    let r := Unify.Spread.apply X.O X.E st.attrs st.merged ps
    let b ← classProp C (oget r.2 "class")
    pure { cls := setClass st.cls b hash ds, attrs := r.1, merged := r.2 }
  else do
    let u ← classIn C dyn sc as
    pure { st with cls := setClass st.cls u.1 hash u.2 }

/-- A template of elements (sec-instantiatefragment): a regular element with its namespace and tag
    name, or a `<svelte:element>` with its static namespace and tag expression; each with its
    scoping class, if it is scoped (sec-styling), its start tag and its content. -/
inductive TNode where
  | el (ns : Ns) (tag : String) (hash : Option String) (items : List AttrItem) (kids : List TNode)
  | dyn (ns : Ns) (tag : Js) (hash : Option String) (items : List AttrItem) (kids : List TNode)

/-- The instance of a template node: an element, or a `<svelte:element>` with its current tag and
    element, or without one (svelte-element.falsy). -/
inductive TInst (V : Type) where
  | el (st : ElSt V) (kids : List (TInst V))
  | none
  | dyn (tag : String) (st : ElSt V) (kids : List (TInst V))

/-- The element and the content that a step of a regular element starts from: those of the instance,
    or a new element (markup.element.create). -/
def keptEl (ns : Ns) : Option (TInst V) → ElSt V × List (TInst V)
  | some (.el st ks) => (st, ks)
  | _ => (fresh ns, [])

/-- The element and the content that a step of a `<svelte:element>` with the tag `t` starts from:
    those of the instance while the tag is the same (svelte-element.tag-same), or a new element. -/
def keptDyn (ns : Ns) (t : String) : Option (TInst V) → ElSt V × List (TInst V)
  | some (.dyn t0 st ks) => if t0 = t then (st, ks) else (fresh ns, [])
  | _ => (fresh ns, [])

mutual
/-- Mount a node (`x` is none) or update its instance `x` (sec-instantiatefragment,
    sec-createsvelteelement): a regular element is kept; a `<svelte:element>` keeps its element
    while the tag is the same (svelte-element.tag-same), and creates one when it changes. -/
def stepN (X : SX V) (C : RCtx V) (sc : Scope V) : TNode → Option (TInst V) → R V (TInst V)
  | .el ns _ hash items kids, x => do
    let st ← elStep X C false sc hash items (keptEl ns x).1
    let ks ← stepL X C sc kids (keptEl ns x).2
    pure (.el st ks)
  | .dyn ns te hash items kids, x => do
    let v ← C.eval sc te
    if C.truthy v then
      match C.string? v with
      | some t => do
        let st ← elStep X C true sc hash items (keptDyn (creationNs ns t) t x).1
        let ks ← stepL X C sc kids (keptDyn (creationNs ns t) t x).2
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
    order (sec-term-mount, class.update). -/
def run (X : SX V) (C : RCtx V) (ts : List TNode) (scs : List (Scope V)) : R V (List (TInst V)) :=
  scs.foldlM (fun is sc => stepL X C sc ts is) []

/-- An element of an instance, with its start tag. -/
structure Host (V : Type) where
  /-- whether it is the element of a `<svelte:element>` -/
  dyn : Bool
  hash : Option String
  items : List AttrItem
  st : ElSt V

/-- The class list of an element (class.truthy). -/
def Host.classList (h : Host V) : List String := attrTokens h.st.cls.attr

mutual
/-- The elements of the instance of a node, in document order. -/
def hostsN : TNode → TInst V → List (Host V)
  | .el _ _ hash items kids, .el st ks => ⟨false, hash, items, st⟩ :: hostsL kids ks
  | .dyn _ _ hash items kids, .dyn _ st ks => ⟨true, hash, items, st⟩ :: hostsL kids ks
  | _, _ => []
/-- The elements of the instance of a fragment, in document order. -/
def hostsL : List TNode → List (TInst V) → List (Host V)
  | t :: ts, x :: xs => hostsN t x ++ hostsL ts xs
  | _, _ => []
end

mutual
/-- The start tags of a template, each with the scoping class. -/
def tagsN : TNode → List (Option String × List AttrItem)
  | .el _ _ hash items kids | .dyn _ _ hash items kids => (hash, items) :: tagsL kids
/-- The start tags of a fragment. -/
def tagsL : List TNode → List (Option String × List AttrItem)
  | [] => []
  | t :: ts => tagsN t ++ tagsL ts
end

/-- The class names of the `class:` directives of a start tag, in source order
    (sec-class-directive-syntax). -/
def classNames (items : List AttrItem) : List String :=
  items.filterMap fun i => match i with
    | .directive d => if d.kind = .class_ then some d.name else none
    | _ => none

/-- What the early errors and the syntax guarantee of a start tag (`Pkg14ElementDirectives03Reqs`):
    its `class:` directives have different names (attr.duplicate), which are not empty
    (class.name.missing) and have no white space (sec-class-directive-syntax); and the scoping class
    is a class name (sec-styling). -/
structure TagOK (p : Option String × List AttrItem) : Prop where
  distinct : (classNames p.2).Nodup
  names : ∀ n ∈ classNames p.2, ValidName n
  scoping : ∀ h ∈ p.1, ValidName h

/-! ## The values of a start tag, item by item -/

/-- The result of a computation that ends normally. -/
theorem bind_ok {α β : Type} {x : R V α} {f : α → R V β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem lowerAttrs_ok {i : AttrItem} {is : List AttrItem} {as : List RAttr}
    (h : lowerAttrs (i :: is) = .ok as) : ∃ tail, lowerAttrs is = .ok tail ∧
      (as = tail ∨ ∃ a, as = a :: tail) ∧
      (∀ d, i = .directive d → d.kind = .class_ → as =
        .classDir d.name ((d.value.bind AttrValue.singleExpression?).getD (identJs d.name d.nameSpan)) :: tail) ∧
      ((∀ d, i = .directive d → d.kind ≠ .class_) → dirsOf as = dirsOf tail) := by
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
      refine ⟨?_, (fun d h' => by cases h'), fun _ => ?_⟩
      · split at h
        · cases h; exact .inr ⟨_, rfl⟩
        · split at h
          · cases h; exact .inr ⟨_, rfl⟩
          · split at h
            · split at h <;> cases h
              · exact .inr ⟨_, rfl⟩
              · exact .inl rfl
            · cases h; exact .inr ⟨_, rfl⟩
      · split at h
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
          exact ⟨.inr ⟨_, rfl⟩, (fun d' hd' hk' => by cases hd'; first | rfl | (rw [hk] at hk'; cases hk')),
            fun hn => by first | rfl | exact absurd hk (hn d rfl)⟩
        | cases h
          exact ⟨.inl rfl, (fun d' hd' hk' => by cases hd'; rw [hk] at hk'; cases hk'), fun _ => rfl⟩
        | cases h
        | (split at h
           · cases h
             exact ⟨.inr ⟨_, rfl⟩, (fun d' hd' hk' => by cases hd'; rw [hk] at hk'; cases hk'), fun _ => rfl⟩
           · cases h)
    | attach e sp => cases h; exact ⟨.inl rfl, (fun d h' => by cases h'), fun _ => rfl⟩
    | spread e sp => cases h

/-- The condition expression of a `class:` directive (sec-class-directive-syntax): the expression of
    its value, or an identifier reference whose name is the class name. -/
def condition (d : Directive) : Js :=
  (d.value.bind AttrValue.singleExpression?).getD (identJs d.name d.nameSpan)

/-- The directives of a start tag with their condition expressions, in source order. -/
def conditions (items : List AttrItem) : List (String × Js) :=
  items.filterMap fun i => match i with
    | .directive d => if d.kind = .class_ then some (d.name, condition d) else none
    | _ => none

theorem lowerAttrs_dirs : ∀ {items : List AttrItem} {as : List RAttr}, lowerAttrs items = .ok as →
    dirsOf as = conditions items
  | [], as, h => by cases h; rfl
  | i :: is, as, h => by
    obtain ⟨tail, ht, -, h1, h2⟩ := lowerAttrs_ok h
    have ih := lowerAttrs_dirs ht
    by_cases hc : ∃ d, i = .directive d ∧ d.kind = .class_
    · obtain ⟨d, rfl, hk⟩ := hc
      rw [h1 d rfl hk]
      simp only [conditions, List.filterMap_cons, hk, ite_true]
      rw [dirsOf, List.filterMap_cons]
      exact congrArg _ ih
    · rw [h2 (fun d hd hk => hc ⟨d, hd, hk⟩), ih]
      unfold conditions
      rw [List.filterMap_cons]
      cases i with
      | directive d => simp [show d.kind ≠ .class_ from fun hk => hc ⟨d, rfl, hk⟩]
      | _ => rfl

theorem conditions_own (items : List AttrItem) : conditions (ownItems items) = conditions items := by
  induction items with
  | nil => rfl
  | cons i is ih =>
    unfold ownItems conditions at *
    rw [List.filter_cons]
    split
    · rw [List.filterMap_cons, List.filterMap_cons, ih]
    · rename_i h
      rw [List.filterMap_cons, ih]
      cases i with
      | directive d =>
        have : d.kind ≠ .class_ := by intro hk; simp [isLowered, hk] at h
        simp [this]
      | _ => rfl

/-- **Every start tag is lowered**: no attribute or directive takes an element out of the theorems. -/
theorem lowered_ok (items : List AttrItem) : ∃ as, lowered (V := V) items = .ok as := by
  suffices h : ∃ as, lowerAttrs (ownItems items) = .ok as by
    obtain ⟨as, h⟩ := h
    exact ⟨as, by unfold lowered; rw [h]⟩
  induction items with
  | nil => exact ⟨[], rfl⟩
  | cons i is ih =>
    obtain ⟨tail, ht⟩ := ih
    unfold ownItems at *
    rw [List.filter_cons]
    split
    · rename_i h
      rw [lowerAttrs, ht]
      simp only [bind, Except.bind]
      cases i with
      | «attribute» a =>
        dsimp only
        split
        · exact ⟨_, rfl⟩
        · split
          · exact ⟨_, rfl⟩
          · split
            · split <;> exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
      | directive d =>
        cases hk : d.kind <;> simp only [isLowered, hk, Bool.false_eq_true] at h <;>
          simp only [hk] <;> first
          | exact ⟨_, rfl⟩
          | (rw [ite_eq_left h]; exact ⟨_, rfl⟩)
      | attach e sp => exact ⟨_, rfl⟩
      | spread e sp => cases h
    · exact ⟨tail, ht⟩

theorem conditions_names (items : List AttrItem) : (conditions items).map (·.1) = classNames items := by
  unfold conditions classNames
  rw [List.map_filterMap]
  congr 1; funext i
  cases i with
  | directive d => dsimp only; split <;> rfl
  | _ => rfl

theorem lowered_dirs {items : List AttrItem} {as : List RAttr} (h : lowered (V := V) items = .ok as) :
    dirsOf as = conditions items := by
  unfold lowered at h
  cases hl : lowerAttrs (ownItems items) with
  | error m => rw [hl] at h; cases h
  | ok as' => rw [hl] at h; cases h; rw [lowerAttrs_dirs hl, conditions_own]

theorem evalDirs_names {C : RCtx V} {sc : Scope V} : ∀ {ds : List (String × Js)} {bs : List (String × Bool)},
    evalDirs C sc ds = .ok bs → bs.map (·.1) = ds.map (·.1)
  | [], bs, h => by cases h; rfl
  | (n, e) :: ds, bs, h => by
    obtain ⟨v, -, h⟩ := bind_ok h
    obtain ⟨rest, hr, h⟩ := bind_ok h
    cases h
    simp [evalDirs_names hr]

/-- The value of a directive in the list is ToBoolean of the value of its condition expression. -/
theorem evalDirs_mem {C : RCtx V} {sc : Scope V} {n : String} {e : Js} :
    ∀ {ds : List (String × Js)} {bs : List (String × Bool)}, evalDirs C sc ds = .ok bs → (n, e) ∈ ds →
      ∃ v, C.eval sc e = .ok v ∧ (n, C.truthy v) ∈ bs
  | [], _, _, hm => by cases hm
  | (m, f) :: ds, bs, h, hm => by
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨rest, hr, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact ⟨v, hv, List.mem_cons_self⟩
    · obtain ⟨w, h1, h2⟩ := evalDirs_mem hr hm
      exact ⟨w, h1, List.mem_cons_of_mem _ h2⟩

/-- ToClassAttribute(ToClassValue(value)) of a `class` attribute, the base of ClassTokenSet
    (sec-classtokenset, sec-toclassvalue): on a `<svelte:element>` (`dyn`) every value is converted
    with ToClassValue; on a regular element an unquoted expression is (`clsx`), and an attribute
    without a value is `true`. -/
def attrBase (C : RCtx V) (dyn : Bool) (sc : Scope V) (v : AVal) (clsx : Bool) : R V (Option String) :=
  match dyn, v with
  | true, v => do
    let w ← attrValue C sc v
    C.classOf true w
  | false, .bool => C.classOf true C.true_
  | false, v => classBase C sc clsx v

theorem attrStep_base {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc acc' : AttrAcc V} {v : AVal} {c : Bool}
    (h : attrStep C dyn sc acc (.classAttr v c) = .ok acc') :
    ∃ b bd, attrBase C dyn sc v c = .ok bd ∧
      acc' = { acc with classBase := some b, classDirBase := some bd } := by
  unfold attrStep at h
  cases dyn with
  | true =>
    simp only [ite_true] at h
    obtain ⟨w, h1, h⟩ := bind_ok h
    obtain ⟨b, h2, h⟩ := bind_ok h
    cases h
    exact ⟨b, b, by simp only [attrBase, h1]; exact h2, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b, h1, h⟩ := bind_ok h
    cases v with
    | bool =>
      obtain ⟨bd, h2, h⟩ := bind_ok h
      cases h
      exact ⟨b, bd, h2, rfl⟩
    | _ => cases h; exact ⟨b, b, h1, rfl⟩

/-- What one item of a start tag adds to the class of the accumulator of `attrsOf`. -/
theorem attrStep_class {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc acc' : AttrAcc V} {a : RAttr}
    (h : attrStep C dyn sc acc a = .ok acc') :
    (∀ n e, a = .classDir n e → ∃ v, C.eval sc e = .ok v ∧
      acc'.classDirs = acc.classDirs ++ [(n, C.truthy v)] ∧ acc'.classDirBase = acc.classDirBase) ∧
    ((∀ n e, a ≠ .classDir n e) → acc'.classDirs = acc.classDirs) ∧
    ((∀ v c, a ≠ .classAttr v c) → acc'.classDirBase = acc.classDirBase) := by
  cases a with
  | classDir n e =>
    unfold attrStep at h; dsimp only at h
    obtain ⟨v, hv, h⟩ := bind_ok h
    cases h
    exact ⟨fun n' e' he => by cases he; exact ⟨v, hv, rfl, rfl⟩, fun hn => absurd rfl (hn n e), fun _ => rfl⟩
  | attr n v =>
    refine ⟨fun _ _ h => (by cases h), fun _ => ?_, fun _ => ?_⟩
    all_goals
      unfold attrStep at h
      cases dyn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
      · obtain ⟨s, -, h⟩ := bind_ok h
        cases s <;> cases h <;> rfl
      · obtain ⟨w, -, h⟩ := bind_ok h
        obtain ⟨s, -, h⟩ := bind_ok h
        cases s <;> cases h <;> rfl
  | classAttr v c =>
    refine ⟨fun _ _ h => (by cases h), fun _ => ?_, fun hn => absurd rfl (hn v c)⟩
    obtain ⟨b, bd, -, rfl⟩ := attrStep_base h
    rfl
  | styleAttr v =>
    refine ⟨fun _ _ h => (by cases h), fun _ => ?_, fun _ => ?_⟩
    all_goals
      unfold attrStep at h
      cases dyn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
      · obtain ⟨s, -, h⟩ := bind_ok h
        cases h; rfl
      · obtain ⟨w, -, h⟩ := bind_ok h
        obtain ⟨s, -, h⟩ := bind_ok h
        cases h; rfl
  | styleDir n v imp =>
    unfold attrStep at h; dsimp only at h
    obtain ⟨b, -, h⟩ := bind_ok h
    refine ⟨fun _ _ h => (by cases h), fun _ => ?_, fun _ => ?_⟩
    all_goals
      split at h
      · cases h; rfl
      · obtain ⟨s, -, h⟩ := bind_ok h; cases h; rfl
  | event t e =>
    unfold attrStep at h; dsimp only at h
    obtain ⟨b, -, h⟩ := bind_ok h
    refine ⟨fun _ _ h => (by cases h), fun _ => ?_, fun _ => ?_⟩
    all_goals split at h <;> cases h <;> rfl

theorem fold_dirs {C : RCtx V} {dyn : Bool} {sc : Scope V} : ∀ {as : List RAttr} {acc acc' : AttrAcc V},
    as.foldlM (attrStep C dyn sc) acc = .ok acc' →
      ∃ ds, evalDirs C sc (dirsOf as) = .ok ds ∧ acc'.classDirs = acc.classDirs ++ ds
  | [], acc, acc', h => by cases h; exact ⟨[], rfl, by simp⟩
  | a :: as, acc, acc', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := bind_ok h
    obtain ⟨ds, h2, h3⟩ := fold_dirs h
    obtain ⟨s1, s2, -⟩ := attrStep_class h1
    by_cases hc : ∃ n e, a = .classDir n e
    · obtain ⟨n, e, rfl⟩ := hc
      obtain ⟨v, hv, h4, -⟩ := s1 n e rfl
      refine ⟨(n, C.truthy v) :: ds, ?_, by rw [h3, h4]; simp⟩
      show evalDirs C sc ((n, e) :: dirsOf as) = _
      simp only [evalDirs, hv, h2]; rfl
    · have hn : ∀ n e, a ≠ .classDir n e := fun n e he => hc ⟨n, e, he⟩
      refine ⟨ds, ?_, by rw [h3, s2 hn]⟩
      have : dirsOf (a :: as) = dirsOf as := by
        unfold dirsOf
        rw [List.filterMap_cons]
        cases a with
        | classDir n e => exact absurd rfl (hn n e)
        | _ => rfl
      rw [this]; exact h2

/-- The last `class` attribute of a lowered start tag. -/
def lastClass : List RAttr → Option (AVal × Bool)
  | [] => none
  | a :: as => (lastClass as).or (match a with
    | .classAttr v c => some (v, c)
    | _ => none)

theorem fold_base {C : RCtx V} {dyn : Bool} {sc : Scope V} : ∀ {as : List RAttr} {acc acc' : AttrAcc V},
    as.foldlM (attrStep C dyn sc) acc = .ok acc' → match lastClass as with
      | none => acc'.classDirBase = acc.classDirBase
      | some (v, c) => ∃ b, attrBase C dyn sc v c = .ok b ∧ acc'.classDirBase = some b
  | [], acc, acc', h => by cases h; rfl
  | a :: as, acc, acc', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := bind_ok h
    have ih := fold_base h
    unfold lastClass
    cases hl : lastClass as with
    | some p => rw [hl] at ih; exact ih
    | none =>
      rw [hl] at ih
      dsimp only at ih
      by_cases hc : ∃ v c, a = .classAttr v c
      · obtain ⟨v, c, rfl⟩ := hc
        obtain ⟨b, bd, h2, rfl⟩ := attrStep_base h1
        exact ⟨bd, h2, ih⟩
      · have hn : ∀ v c, a ≠ .classAttr v c := fun v c he => hc ⟨v, c, he⟩
        have := (attrStep_class h1).2.2 hn
        cases a with
        | classAttr v c => exact absurd rfl (hn v c)
        | _ => exact ih.trans this

/-- The directive values of a start tag without a spread attribute are those of its `class:`
    directives, in source order. -/
theorem classIn_dirs {C : RCtx V} {dyn : Bool} {sc : Scope V} {as : List RAttr} {b : Option String}
    {ds : List (String × Bool)} (h : classIn C dyn sc as = .ok (b, ds)) :
    evalDirs C sc (dirsOf as) = .ok ds := by
  obtain ⟨acc, h1, h⟩ := bind_ok h
  obtain ⟨ds', h2, h3⟩ := fold_dirs h1
  cases h
  rw [h2, h3]
  rfl

theorem startTag_dirs {X : SX V} {C : RCtx V} {dyn : Bool} {sc : Scope V} {items : List AttrItem}
    {b : Option String} {ds : List (String × Bool)} (h : startTag X C dyn sc items = .ok (b, ds)) :
    evalDirs C sc (conditions items) = .ok ds := by
  obtain ⟨as, h1, h⟩ := bind_ok h
  rw [← lowered_dirs h1]
  split at h
  · obtain ⟨ps, -, h⟩ := bind_ok h
    obtain ⟨ds', h2, h⟩ := bind_ok h
    obtain ⟨b', -, h⟩ := bind_ok h
    cases h; exact h2
  · exact classIn_dirs h

theorem startTag_names {X : SX V} {C : RCtx V} {dyn : Bool} {sc : Scope V} {items : List AttrItem}
    {b : Option String} {ds : List (String × Bool)} (h : startTag X C dyn sc items = .ok (b, ds)) :
    ds.map (·.1) = classNames items := by
  rw [evalDirs_names (startTag_dirs h), conditions_names]

/-! ## The merged object -/

/-- The `class` of the merged object after steps 1 to 4 of ApplySpreadAttributes has the class of the
    last `class` in the source order of the attributes and spread properties, and no class when there
    is none, also when the previous merged object had one (class.spread, attr.spread.removed). -/
theorem apply_class {X : SX V} {C : RCtx V} (HL : ClassLaws X C) (s : ElS V) (prev : Obj V)
    (ps : List (String × V)) :
    classProp C (oget (Unify.Spread.apply X.O X.E s prev ps).2 "class") = classProp C (lastOf ps "class") := by
  have hv : ∀ o : Obj V, classProp C (oget (Unify.Spread.step4 X.O o) "class") = classProp C (oget o "class") := by
    intro o
    unfold Unify.Spread.step4
    cases ho : oget o "class" with
    | none => simp only [ho]
    | some c =>
      simp only
      split
      · rename_i ht
        rw [BindEventsExt.Markup.oget_oset]
        exact HL.value c ht
      · rw [ho]
  rw [Unify.Spread.apply_snd, hv, Unify.Spread.oget_withRemoved, ← BindEventsExt.Markup.merge_last]
  split
  · rfl
  · rename_i hn
    rw [Unify.Spread.oget_none_of_not_has _ _ (by simpa using hn)]
    split
    · exact HL.null
    · rfl

/-! ## The invariant -/

/-- The state of an element before a step: it has just been created, or its class is that of earlier
    values of its directives. -/
def Was (hash : Option String) (items : List AttrItem) (st : ElSt V) : Prop :=
  st.cls.cache = none ∨ ∃ b ds, Good st.cls b hash ds ∧ ds.map (·.1) = classNames items

/-- The class of an element is ClassTokenSet for the values of its start tag in the scope `sc`
    (class.set). -/
def Now (X : SX V) (C : RCtx V) (sc : Scope V) (h : Host V) : Prop :=
  ∃ b ds, startTag X C h.dyn sc h.items = .ok (b, ds) ∧ Good h.st.cls b h.hash ds

/-- The class value and directive values of a run are those of the start tag, whatever the state. -/
theorem elStep_eq {X : SX V} {C : RCtx V} (HL : ClassLaws X C) (dyn : Bool) (sc : Scope V)
    (hash : Option String) (items : List AttrItem) (st : ElSt V) :
    (elStep X C dyn sc hash items st).map (·.cls) =
      (startTag X C dyn sc items).map (fun u => setClass st.cls u.1 hash u.2) := by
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
          simp only [apply_class HL]
          cases classProp C (lastOf ps "class") <;> rfl
    · cases classIn C dyn sc as <;> rfl

theorem elStep_ok {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {dyn : Bool} {sc : Scope V}
    {hash : Option String} {items : List AttrItem} {st st' : ElSt V}
    (h : elStep X C dyn sc hash items st = .ok st') :
    ∃ b ds, startTag X C dyn sc items = .ok (b, ds) ∧ st'.cls = setClass st.cls b hash ds := by
  have := elStep_eq HL dyn sc hash items st
  rw [h] at this
  cases hs : startTag X C dyn sc items with
  | error m => rw [hs] at this; cases this
  | ok u =>
    rw [hs] at this
    simp only [Except.map, Except.ok.injEq] at this
    exact ⟨u.1, u.2, rfl, this⟩

/-- One run brings an element to the values of its start tag in the scope of the run. -/
theorem elStep_now {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {dyn : Bool} {sc : Scope V}
    {hash : Option String} {items : List AttrItem} {st st' : ElSt V} (hok : TagOK (hash, items))
    (hw : Was hash items st) (h : elStep X C dyn sc hash items st = .ok st') :
    Now X C sc ⟨dyn, hash, items, st'⟩ := by
  obtain ⟨b, ds, hs, he⟩ := elStep_ok HL h
  have hn := startTag_names hs
  refine ⟨b, ds, hs, ?_⟩
  show Good st'.cls b hash ds
  rw [he]
  refine setClass_good (by rw [hn]; exact hok.distinct) (fun d hd => hok.names _ ?_) hok.scoping ?_
  · show d.1 ∈ classNames items
    rw [← hn]; exact List.mem_map.mpr ⟨d, hd, rfl⟩
  · rw [hn]; exact hw

theorem Now.was {X : SX V} {C : RCtx V} {sc : Scope V} {h : Host V} (hn : Now X C sc h) :
    Was h.hash h.items h.st := by
  obtain ⟨b, ds, hs, hg⟩ := hn
  exact .inr ⟨b, ds, hg, startTag_names hs⟩

theorem hostsL_nil (ts : List TNode) : hostsL (V := V) ts [] = [] := by cases ts <;> rfl

theorem kept_el {Q : Host V → Prop} (h0 : ∀ dyn hash items ns, Q ⟨dyn, hash, items, fresh ns⟩)
    {ns : Ns} {tag : String} {hash : Option String} {items : List AttrItem} {kids : List TNode}
    {x : Option (TInst V)} (hq : ∀ y ∈ x, ∀ h ∈ hostsN (.el ns tag hash items kids) y, Q h) :
    Q ⟨false, hash, items, (keptEl ns x).1⟩ ∧ ∀ h ∈ hostsL kids (keptEl ns x).2, Q h := by
  rcases x with _ | ⟨st, ks⟩ | _ | ⟨t, st, ks⟩ <;> unfold keptEl <;> dsimp only
  · exact ⟨h0 _ _ _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · exact ⟨hq _ rfl _ (by simp [hostsN]), fun z hz => hq _ rfl z (by simp [hostsN, hz])⟩
  · exact ⟨h0 _ _ _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · exact ⟨h0 _ _ _ _, by rw [hostsL_nil]; intro _ h; cases h⟩

theorem kept_dyn {Q : Host V → Prop} (h0 : ∀ dyn hash items ns, Q ⟨dyn, hash, items, fresh ns⟩)
    {ns ns' : Ns} {te : Js} {t : String} {hash : Option String} {items : List AttrItem} {kids : List TNode}
    {x : Option (TInst V)} (hq : ∀ y ∈ x, ∀ h ∈ hostsN (.dyn ns te hash items kids) y, Q h) :
    Q ⟨true, hash, items, (keptDyn ns' t x).1⟩ ∧ ∀ h ∈ hostsL kids (keptDyn ns' t x).2, Q h := by
  rcases x with _ | ⟨st, ks⟩ | _ | ⟨t0, st, ks⟩ <;> unfold keptDyn <;> dsimp only
  · exact ⟨h0 _ _ _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · exact ⟨h0 _ _ _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · exact ⟨h0 _ _ _ _, by rw [hostsL_nil]; intro _ h; cases h⟩
  · split
    · exact ⟨hq _ rfl _ (by simp [hostsN]), fun z hz => hq _ rfl z (by simp [hostsN, hz])⟩
    · exact ⟨h0 _ _ _ _, by rw [hostsL_nil]; intro _ h; cases h⟩

section
variable (X : SX V) (C : RCtx V) (sc : Scope V) {P Q : Host V → Prop} {T : Option String × List AttrItem → Prop}

mutual
/-- If every run of an element from a new element, or from one with `Q`, gives `P`, then a step gives
    every element `P`. -/
theorem stepN_hosts (h0 : ∀ dyn hash items ns, Q ⟨dyn, hash, items, fresh ns⟩)
    (hs : ∀ dyn hash items st st', T (hash, items) → Q ⟨dyn, hash, items, st⟩ →
      elStep X C dyn sc hash items st = .ok st' → P ⟨dyn, hash, items, st'⟩) :
    ∀ (t : TNode) (x : Option (TInst V)) (x' : TInst V), stepN X C sc t x = .ok x' →
      (∀ p ∈ tagsN t, T p) → (∀ y ∈ x, ∀ h ∈ hostsN t y, Q h) → ∀ h ∈ hostsN t x', P h
  | .el ns tag hash items kids, x, x', h, ht, hq => by
    rw [stepN] at h
    obtain ⟨st, h1, h⟩ := bind_ok h
    obtain ⟨ks, h2, h⟩ := bind_ok h
    cases h
    have hT : T (hash, items) := ht _ (by simp [tagsN])
    have hK : ∀ p ∈ tagsL kids, T p := fun p hp => ht p (by simp [tagsN, hp])
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · refine hs _ _ _ _ _ hT ?_ h1
      exact (kept_el h0 hq).1
    · exact stepL_hosts h0 hs kids _ ks h2 hK (kept_el h0 hq).2 y hy
  | .dyn ns te hash items kids, x, x', h, ht, hq => by
    rw [stepN] at h
    obtain ⟨v, -, h⟩ := bind_ok h
    have hT : T (hash, items) := ht _ (by simp [tagsN])
    have hK : ∀ p ∈ tagsL kids, T p := fun p hp => ht p (by simp [tagsN, hp])
    split at h
    · split at h
      · rename_i t _
        obtain ⟨st, h1, h⟩ := bind_ok h
        obtain ⟨ks, h2, h⟩ := bind_ok h
        cases h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · refine hs _ _ _ _ _ hT ?_ h1
          exact (kept_dyn h0 hq).1
        · exact stepL_hosts h0 hs kids _ ks h2 hK (kept_dyn h0 hq).2 y hy
      · cases h
    · cases h
      intro y hy; simp [hostsN] at hy
theorem stepL_hosts (h0 : ∀ dyn hash items ns, Q ⟨dyn, hash, items, fresh ns⟩)
    (hs : ∀ dyn hash items st st', T (hash, items) → Q ⟨dyn, hash, items, st⟩ →
      elStep X C dyn sc hash items st = .ok st' → P ⟨dyn, hash, items, st'⟩) :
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

theorem run_was {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {ts : List TNode}
    (hok : ∀ p ∈ tagsL ts, TagOK p) (scs : List (Scope V)) : ∀ (js is : List (TInst V)),
    (∀ h ∈ hostsL ts js, Was h.hash h.items h.st) →
    scs.foldlM (fun is sc => stepL X C sc ts is) js = .ok is → ∀ h ∈ hostsL ts is, Was h.hash h.items h.st := by
  induction scs with
  | nil => intro js is hj h; cases h; exact hj
  | cons sc scs ih =>
    intro js is hj h
    rw [List.foldlM_cons] at h
    obtain ⟨ks, h1, h⟩ := bind_ok h
    refine ih ks is ?_ h
    exact stepL_hosts X C sc (P := fun h => Was h.hash h.items h.st) (Q := fun h => Was h.hash h.items h.st)
      (T := TagOK) (fun _ _ _ _ => .inl rfl) (fun _ _ _ _ _ hT hw he => (elStep_now HL hT hw he).was)
      ts js ks h1 hok hj

theorem step_good {X : SX V} {C : RCtx V} (HL : ClassLaws X C) {ts : List TNode}
    (hok : ∀ p ∈ tagsL ts, TagOK p) {scs : List (Scope V)} {sc : Scope V} {is : List (TInst V)}
    (h : run X C ts (scs ++ [sc]) = .ok is) : ∀ h ∈ hostsL ts is, Now X C sc h := by
  obtain ⟨js, h1, h2⟩ := run_snoc h
  refine stepL_hosts X C sc (Q := fun h => Was h.hash h.items h.st) (T := TagOK)
    (fun _ _ _ _ => .inl rfl) (fun _ _ _ _ _ hT hw he => elStep_now HL hT hw he) ts js is h2 hok ?_
  exact run_was HL hok scs [] js (by rw [hostsL_nil]; intro _ h; cases h) h1

end SvelteRender.Pkg14ElementDirectives03
