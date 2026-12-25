/-
  Annex D.6 (SvelteRender), work package 13-transitions-02: global and local transition directives
  (transition.modifier.global, transition.modifier.local; animate.syntax, "modifiers are accepted
  and ignored"), from the abstract syntax of a component to the transition machine of
  MotionUnits.lean.

  * `lowerTemplate` turns the template of a component (`SvelteCore.Component`) into the template of
    the machine (`MotionU.UNode`): `dirOf` gives the [[Intro]], [[Outro]] and [[Global]] of a
    directive (sec-transition-manager), and the variables that hold its function reference and its
    parameters.
  * `schedules_iff` and `transitionsOf_iff` say what a global directive is for: they characterize
    the two decisions of the machine that read [[Global]], MaybeScheduleIntro
    (sec-maybescheduleintro) and TransitionsOf (sec-transitionsof), by the modifiers `global` of the
    directive.
  * `template_modifiers` and `template_onlyGlobal`: a component runs the same template of the
    machine with any other modifiers, as long as the same transition directives have `global`
    among them.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions02
import SvelteRender.MotionUnits
import SvelteStatic.Pkg13Transitions02Strip

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg13Transitions02

open SvelteCore
open SvelteRender.MotionU
open SvelteStatic.Pkg13Transitions02 (mapItem mapNodes mapNode mapElement mapMotion mapIf mapEach
  mapKey mapOpt mapBranches mapBranch withModifiers mapNodes_eq)
open SvelteStatic.Pkg13Transitions01 (IsMotion IsTransition)

/-! ## The template of the machine -/

/-- The variables of the machine: the index of a variable for the text of each expression that the
    template reads (the test of an if block, the collection of an each block, the tag of
    `<svelte:element>`, a function reference, a parameters expression). -/
abbrev Names := List (String × Nat)

/-- The variable of the expression with the text `t`. -/
def varOf (N : Names) (t : String) : Except String Nat :=
  match N.lookup t with
  | some i => pure i
  | none => throw s!"no variable for {t}"

/-- Whether a transition directive is **global** (transition.modifier.global): its modifiers
    include `global`. -/
def isGlobal (d : Directive) : Bool := d.modifiers.any (· == "global")

/-- The record of a directive with the variables of its function reference and its parameters. -/
def udir (d : Directive) (fnVar : Nat) (parVar : Option Nat) : UDir where
  isIn := d.kind == .transition || d.kind == .in_
  isOut := d.kind == .transition || d.kind == .out
  global := isGlobal d
  fnVar := fnVar
  parVar := parVar

/-- The directive of a transition manager (sec-transition-manager): [[Intro]] and [[Outro]] from the
    kind (transition.direction), [[Global]] from the modifiers, the function reference
    (transition.name.member) and the parameters expression. -/
def dirOf (N : Names) (d : Directive) : Except String UDir := do
  let fnVar ← varOf N (functionRef d.name).text
  let parVar ← match d.value with
    | none => pure none
    | some v => match v.singleExpression? with
      | some e => some <$> varOf N e.text
      | none => throw "the value of a transition directive is not one expression"
  return udir d fnVar parVar

/-- The transition directive of an item of a start tag, if it is one. -/
def transitionOf : AttrItem → Option Directive
  | .directive d => if d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out then some d else none
  | _ => none

/-- The transition directives of a start tag, in source order. -/
def dirsOf (N : Names) (items : List AttrItem) : Except String (List UDir) :=
  (items.filterMap transitionOf).mapM (dirOf N)

/-- The `animate:` directive of a start tag: the variable of its function reference, which is the
    index of the configuration of the animation function. Its modifiers are not read
    (animate.syntax). -/
def animOf (N : Names) (items : List AttrItem) : Except String (Option Nat) :=
  match items.findSome? (fun
    | .directive d => if d.kind = .animate then some d.name else none
    | _ => none) with
  | some n => some <$> varOf N (functionRef n).text
  | none => pure none

/-- The text of the attribute `n` of a start tag. -/
def textOf (items : List AttrItem) (n : String) : Option String :=
  items.findSome? (fun
    | .attribute a => if a.name == n then (match a.value with
        | .chunks _ [.text _ t _] => some t
        | _ => none) else none
    | _ => none)

/-- The number of an element: its attribute `id` without the first character. -/
def idOf (items : List AttrItem) : Except String Nat :=
  match (textOf items "id").bind (fun t => (String.ofList (t.toList.drop 1)).toNat?) with
  | some i => pure i
  | none => throw "an element needs an attribute id=\"e<n>\""

/-- The tag expression of `<svelte:element>`. -/
def tagOf (items : List AttrItem) : Option String :=
  items.findSome? (fun
    | .attribute a => if a.name == "this" then a.value.singleExpression?.map (·.text) else none
    | _ => none)

/-- The template of the machine for a fragment (sec-instantiatefragment): elements,
    `<svelte:element>`, if blocks without `{:else}`, keyed each blocks and key blocks; text and
    comments are dropped. `n` bounds the nesting. -/
def lowerNodes (N : Names) : Nat → List Node → Except String (List UNode)
  | 0, _ => throw "template nested too deeply"
  | n + 1, ns => do
    let out ← ns.mapM (fun node => match node with
      | .element e => do
        let id ← idOf e.attributes
        let dirs ← dirsOf N e.attributes
        let kids ← lowerNodes N n e.children
        if e.form = .regular then
          return [UNode.el id dirs (← animOf N e.attributes) none kids]
        else if e.form = .special .element then
          match tagOf e.attributes with
          | some t => return [UNode.dyn id (← varOf N t) dirs none kids]
          | none => throw "svelte:element without this"
        else throw "unsupported element"
      | .ifBlock b => match b.branches, b.alternate with
        | [br], none => do return [UNode.ifb 0 (← varOf N br.test.text) (← lowerNodes N n br.body)]
        | _, _ => throw "unsupported: {:else}"
      | .eachBlock b => match b.key, b.fallback with
        | some _, none => do
          return [UNode.each 0 (← varOf N b.expression.text) (← lowerNodes N n b.body)]
        | _, _ => throw "unsupported each block"
      | .keyBlock b => do return [UNode.keyb 0 (← varOf N b.expression.text) (← lowerNodes N n b.body)]
      | .text _ | .comment _ => return []
      | _ => throw "unsupported node")
    return out.flatten

/-- The template of the machine for the template of a component. -/
def lowerTemplate (N : Names) (c : Component) : Except String (List UNode) :=
  lowerNodes N 64 c.fragment

/-! ## Global and local (transition.modifier.global, transition.modifier.local) -/

theorem isGlobal_iff (d : Directive) : isGlobal d = true ↔ "global" ∈ d.modifiers := by
  simp [isGlobal]

/-- What the manager of a directive reads of it (sec-transition-manager). -/
theorem dirOf_spec {N : Names} {d : Directive} {u : UDir} (h : dirOf N d = .ok u) :
    (u.global = true ↔ "global" ∈ d.modifiers) ∧
    (u.isIn = true ↔ d.kind = .transition ∨ d.kind = .in_) ∧
    (u.isOut = true ↔ d.kind = .transition ∨ d.kind = .out) ∧
    N.lookup (functionRef d.name).text = some u.fnVar := by
  unfold dirOf varOf at h
  cases hl : N.lookup (functionRef d.name).text with
  | none => rw [hl] at h; cases h
  | some i =>
    rw [hl] at h
    simp only [pure_bind] at h
    have hk : ∀ a : DirectiveKind, (d.kind == a) = true ↔ d.kind = a := fun a =>
      SvelteStatic.Pkg13Transitions01.kind_beq d.kind a
    have fin : ∀ p, u = udir d i p → (u.global = true ↔ "global" ∈ d.modifiers) ∧
        (u.isIn = true ↔ d.kind = .transition ∨ d.kind = .in_) ∧
        (u.isOut = true ↔ d.kind = .transition ∨ d.kind = .out) ∧ some i = some u.fnVar := by
      rintro p rfl
      exact ⟨isGlobal_iff d, by simp [udir, hk], by simp [udir, hk], rfl⟩
    cases hv : d.value with
    | none => rw [hv] at h; cases h; exact fin none rfl
    | some v =>
      rw [hv] at h
      cases hx : v.singleExpression? with
      | none => simp only [hx] at h; cases h
      | some e =>
        simp only [hx] at h
        cases hp : N.lookup e.text with
        | none => simp only [hp] at h; cases h
        | some j => simp only [hp] at h; cases h; exact fin (some j) rfl

/-- **transition.modifier.global and transition.modifier.local, intros**: MaybeScheduleIntro
    (sec-maybescheduleintro) schedules the intro of a directive exactly when intros are enabled,
    the directive has an intro, and it is global (`global` is among its modifiers) or, being local,
    its element is not inside a scoping block that runs for the first time. `inn` is `none` without
    a scoping block and `some ran` for the innermost one. -/
theorem schedules_iff {N : Names} {d : Directive} {u : UDir} (h : dirOf N d = .ok u) (ie : Bool)
    (inn : Option Bool) :
    schedulesIntro ie u inn = true ↔ ie = true ∧ (d.kind = .transition ∨ d.kind = .in_) ∧
      ("global" ∈ d.modifiers ∨ inn ≠ some false) := by
  obtain ⟨h1, h2, _, _⟩ := dirOf_spec h
  unfold schedulesIntro
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, h1, h2, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl ?_))
  cases inn with
  | none => simp
  | some b => cases b <;> simp

/-- The elements in content (sec-transitionsof): `Holds l b ms m` says that `m` is a manager of an
    element of the content `l`, not inside a unit that is being removed, and `b` says whether a
    scoping block of the content encloses the element. -/
inductive Holds : List INode → Bool → Nat → Prop where
  | here {iid : Nat} {ms : List Nat} {kids rest : List INode} {m : Nat} : m ∈ ms →
      Holds (.el iid ms kids :: rest) false m
  | inside {iid : Nat} {ms : List Nat} {kids rest : List INode} {b : Bool} {m : Nat} :
      Holds kids b m → Holds (.el iid ms kids :: rest) b m
  | unit {sc : Bool} {us : List IUnit} {rest : List INode} {k : Val} {g : Option Nat}
      {kids : List INode} {b : Bool} {m : Nat} : IUnit.mk k .on g kids ∈ us → Holds kids b m →
      Holds (.slot sc us :: rest) (sc || b) m
  | next {n : INode} {rest : List INode} {b : Bool} {m : Nat} : Holds rest b m →
      Holds (n :: rest) b m

section
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [Lean.Grind.OrderedRing F] [DecidableEq F] [DecidableLT F]

mutual
theorem mem_tOfL (S : UState F) : ∀ (l : List INode) (direct : Bool) (m : Nat),
    m ∈ tOfL S direct l ↔ ∃ b x, Holds l b m ∧ S.mgr? m = some x ∧
      (x.dir.global = true ∨ (direct = true ∧ b = false))
  | [], direct, m => by
    simp only [tOfL, List.not_mem_nil, false_iff]
    rintro ⟨b, x, h, _⟩; cases h
  | .el iid ms kids :: rest, direct, m => by
    simp only [tOfL, List.mem_append, List.mem_filter, mem_tOfL S kids, mem_tOfL S rest]
    constructor
    · rintro ((⟨h, h'⟩ | ⟨b, x, h, h1, h2⟩) | ⟨b, x, h, h1, h2⟩)
      · cases hx : S.mgr? m with
        | none => rw [hx] at h'; cases h'
        | some x =>
          rw [hx] at h'
          simp only [Bool.or_eq_true] at h'
          exact ⟨false, x, .here h, rfl, h'.imp id (fun h => ⟨h, rfl⟩)⟩
      · exact ⟨b, x, .inside h, h1, h2⟩
      · exact ⟨b, x, .next h, h1, h2⟩
    · rintro ⟨b, x, h, h1, h2⟩
      cases h with
      | here h =>
        refine .inl (.inl ⟨h, ?_⟩)
        rw [h1]
        simp only [Bool.or_eq_true]
        exact h2.imp id (fun h => h.1)
      | inside h => exact .inl (.inr ⟨b, x, h, h1, h2⟩)
      | next h => exact .inr ⟨b, x, h, h1, h2⟩
  | .slot sc us :: rest, direct, m => by
    simp only [tOfL, List.mem_append, mem_tOfU S us, mem_tOfL S rest]
    constructor
    · rintro (⟨k, g, kids, b, x, hu, h, h1, h2⟩ | ⟨b, x, h, h1, h2⟩)
      · refine ⟨sc || b, x, .unit hu h, h1, h2.imp id (fun h => ?_)⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨h.1.1, by rw [h.1.2, h.2]; rfl⟩
      · exact ⟨b, x, .next h, h1, h2⟩
    · rintro ⟨b, x, h, h1, h2⟩
      cases h with
      | unit hu h =>
        rename_i k g kids b'
        refine .inl ⟨k, g, kids, b', x, hu, h, h1, h2.imp id (fun h => ?_)⟩
        have h' := Bool.or_eq_false_iff.mp h.2
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨h.1, h'.1⟩, h'.2⟩
      | next h => exact .inr ⟨b, x, h, h1, h2⟩
theorem mem_tOfU (S : UState F) : ∀ (us : List IUnit) (direct : Bool) (m : Nat),
    m ∈ tOfU S direct us ↔ ∃ k g kids b x, IUnit.mk k .on g kids ∈ us ∧ Holds kids b m ∧
      S.mgr? m = some x ∧ (x.dir.global = true ∨ (direct = true ∧ b = false))
  | [], direct, m => by simp [tOfU]
  | .mk k st g kids :: rest, direct, m => by
    simp only [tOfU, List.mem_append, mem_tOfU S rest]
    constructor
    · rintro (h | ⟨k', g', kids', b, x, hu, h⟩)
      · split at h
        · rename_i hs
          subst hs
          obtain ⟨b, x, h⟩ := (mem_tOfL S kids direct m).mp h
          exact ⟨k, g, kids, b, x, List.mem_cons_self .., h⟩
        · cases h
      · exact ⟨k', g', kids', b, x, List.mem_cons_of_mem _ hu, h⟩
    · rintro ⟨k', g', kids', b, x, hu, h⟩
      rcases List.mem_cons.mp hu with hu | hu
      · cases hu
        refine .inl ?_
        rw [ite_eq_left rfl]
        exact (mem_tOfL S kids direct m).mpr ⟨b, x, h⟩
      · exact .inr ⟨k', g', kids', b, x, hu, h⟩
end

/-- **transition.modifier.global and transition.modifier.local, outros and resumed intros**: when
    a unit with the content `kids` is removed or selected again, TransitionsOf (sec-transitionsof)
    has the manager `m` of a directive `d` exactly when its element is in the content (outside of
    units that are being removed) and `d` is global (`global` is among its modifiers) or, being
    local, no scoping block of the content encloses the element. -/
theorem transitionsOf_iff (S : UState F) (kids : List INode) (m : Nat) {N : Names} {d : Directive}
    {x : UMgr} (hx : S.mgr? m = some x) (hd : dirOf N d = .ok x.dir) :
    m ∈ tOfL S true kids ↔
      ("global" ∈ d.modifiers ∧ ∃ b, Holds kids b m) ∨ Holds kids false m := by
  rw [mem_tOfL]
  have h1 := (dirOf_spec hd).1
  constructor
  · rintro ⟨b, y, h, hy, h2⟩
    rw [hx] at hy; cases hy
    rcases h2 with h2 | ⟨_, rfl⟩
    · exact .inl ⟨h1.mp h2, b, h⟩
    · exact .inr h
  · rintro (⟨h2, b, h⟩ | h)
    · exact ⟨b, x, h, hx, .inl (h1.mpr h2)⟩
    · exact ⟨false, x, h, hx, .inr ⟨rfl, rfl⟩⟩
end

/-! ## Other modifiers are ignored (transition.modifier.local, animate.syntax) -/

section
variable {g : Directive → List String}

/-- The modifiers `g` have `global` for the same transition directives. An `animate:` directive may
    get any modifiers. -/
def SameGlobal (g : Directive → List String) : Prop :=
  ∀ d, IsTransition d.kind → ("global" ∈ g d ↔ "global" ∈ d.modifiers)

theorem dirOf_modifiers (hg : SameGlobal g) (N : Names) (d : Directive) (hk : IsTransition d.kind) :
    dirOf N (withModifiers g d) = dirOf N d := by
  have : isGlobal (withModifiers g d) = isGlobal d := by
    rw [Bool.eq_iff_iff, isGlobal_iff, isGlobal_iff]; exact hg d hk
  have hu : ∀ a b, udir (withModifiers g d) a b = udir d a b := by
    intro a b; unfold udir; rw [this]; rfl
  unfold dirOf
  simp only [hu]
  rfl

theorem dirsOf_modifiers (hg : SameGlobal g) (N : Names) (items : List AttrItem) :
    dirsOf N (items.map (mapItem (withModifiers g))) = dirsOf N items := by
  unfold dirsOf
  induction items with
  | nil => rfl
  | cons i items ih =>
    cases i with
    | directive d =>
      by_cases ht : IsTransition d.kind
      · have h1 : ∀ d' : Directive, d'.kind = d.kind → transitionOf (.directive d') = some d' :=
          fun d' h => ite_eq_left (by rw [h]; exact ht)
        simp only [List.map_cons, mapItem, ite_eq_left (show IsMotion d.kind from .inl ht)]
        rw [List.filterMap_cons_some (h1 (withModifiers g d) rfl), List.filterMap_cons_some (h1 d rfl),
          List.mapM_cons, List.mapM_cons, ih, dirOf_modifiers hg N d ht]
      · have h1 : ∀ d' : Directive, d'.kind = d.kind → transitionOf (.directive d') = none :=
          fun d' h => ite_eq_right (by rw [h]; exact ht)
        simp only [List.map_cons, mapItem]
        rw [List.filterMap_cons_none (h1 _ (by split <;> rfl)), List.filterMap_cons_none (h1 d rfl), ih]
    | _ => exact ih

theorem findSome_modifiers {β : Type} {f : AttrItem → Option β}
    (h : ∀ d, f (.directive (withModifiers g d)) = f (.directive d)) (items : List AttrItem) :
    (items.map (mapItem (withModifiers g))).findSome? f = items.findSome? f :=
  SvelteStatic.Pkg13Transitions02.findSome_inv
    (SvelteStatic.Pkg13Transitions02.item_inv (fun d _ => h d)) items

theorem lowerNodes_modifiers (hg : SameGlobal g) (N : Names) : ∀ (n : Nat) (ns : List Node),
    lowerNodes N n (mapNodes (withModifiers g) ns) = lowerNodes N n ns
  | 0, _ => rfl
  | n + 1, ns => by
    have ih := lowerNodes_modifiers hg N n
    unfold lowerNodes
    rw [mapNodes_eq, List.mapM_map]
    congr 1
    congr 1
    funext node
    cases node with
    | element e =>
      obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
      have h1 : idOf (attrs.map (mapItem (withModifiers g))) = idOf attrs := by
        unfold idOf textOf; rw [findSome_modifiers (g := g) (fun _ => rfl)]
      have h2 : animOf N (attrs.map (mapItem (withModifiers g))) = animOf N attrs := by
        unfold animOf; rw [findSome_modifiers (g := g) (fun _ => rfl)]
      have h3 : tagOf (attrs.map (mapItem (withModifiers g))) = tagOf attrs := by
        unfold tagOf; rw [findSome_modifiers (g := g) (fun _ => rfl)]
      simp only [Function.comp, mapNode, mapElement, ih, h1, h2, h3, dirsOf_modifiers hg]
    | ifBlock b =>
      obtain ⟨bs, alt, sp⟩ := b
      rcases bs with _ | ⟨⟨t, body, bsp⟩, _ | ⟨_, _⟩⟩ <;> cases alt <;>
        simp only [Function.comp, mapNode, mapIf, mapBranches, mapBranch, mapOpt, ih]
    | eachBlock b =>
      obtain ⟨ex, ctx, idx, key, body, fb, sp⟩ := b
      cases key <;> cases fb <;> simp only [Function.comp, mapNode, mapEach, mapOpt, ih]
    | keyBlock b =>
      obtain ⟨ex, body, sp⟩ := b
      simp only [Function.comp, mapNode, mapKey, ih]
    | snippetBlock b => rfl
    | awaitBlock b => rfl
    | _ => rfl

/-- **transition.modifier.local, "whether or not they include `local`" and "modifiers other than
    `local` and `global` are ignored"; animate.syntax, "modifiers are accepted and ignored"**: the
    machine runs the same template for every component whose transition and animate directives get
    any other modifiers, as long as the same transition directives have `global` among them. Every
    mount, flush and animation frame of the two components is therefore the same. -/
theorem template_modifiers (hg : SameGlobal g) (N : Names) (c : Component) :
    lowerTemplate N (mapMotion (withModifiers g) c) = lowerTemplate N c :=
  lowerNodes_modifiers hg N 64 c.fragment

/-- The modifiers of a directive with only the one that has a meaning: `["global"]` for a global
    transition directive, and none for any other directive. -/
def onlyGlobal (d : Directive) : List String :=
  if IsMotion d.kind ∧ d.kind ≠ .animate ∧ "global" ∈ d.modifiers then ["global"] else []

/-- **A local directive is the directive without modifiers and a global one is the directive with
    the one modifier `global`**, for every component (transition.modifier.global,
    transition.modifier.local). -/
theorem template_onlyGlobal (N : Names) (c : Component) :
    lowerTemplate N (mapMotion (withModifiers onlyGlobal) c) = lowerTemplate N c := by
  refine template_modifiers (fun d hd => ?_) N c
  have hne : d.kind ≠ .animate := by rcases hd with h | h | h <;> rw [h] <;> decide
  unfold onlyGlobal
  by_cases h : "global" ∈ d.modifiers
  · simp [h, hne, show IsMotion d.kind from .inl hd]
  · simp [h]

end

end SvelteRender.Pkg13Transitions02
