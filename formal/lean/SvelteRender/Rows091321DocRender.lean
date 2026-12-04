/-
  Annex D.6 (SvelteRender), area rows-09-13-21: the shown content of the machine of removable
  units (`MotionUnits.lean`) is the DOM that `render` and `update` of the core semantics
  (`Semantics.lean`) give for the same template and the same values.

  * `projL σ ns is` is the shown content of a tree of the machine: its elements and the elements
    of `<svelte:element>` blocks, without the units being removed (outros), the items of an each
    block in the order of the list (the machine does not keep the order of the DOM nodes in the
    list of units; sec-createeachblock step 3.g reorders them, `MotionUnits.eachUpd`).
  * `denL σ ns` is the content that the template selects for the values `σ`.
  * `doc_proj`: `DocL` makes the shown content the selected content; with `kreach_doc`,
    `kreach_proj` proves that on every reachable state the shown content depends only on the
    current values (not on the history of the flushes, the frames or the outros).
  * `trL` translates the template of the machine to the core language of `render`: an element to
    an element with no attribute, `#if` to `{#if x}`, `#key` to `{#key x}`, an each block to
    `{#each x}` and `<svelte:element>` to `<svelte:element this={x}>`, where `varJs v` is an
    expression that reads variable `v`. `rList_tr` proves that `render` gives the DOM of
    `denL σ` when the evaluation of `varJs v` agrees with the value `σ v` for what the block of
    `v` reads of it (`VarsT`: ToBoolean for `#if`, the list length for an each block, ToBoolean
    and the String for `<svelte:element>`, only a value for `#key`).
  * `kreach_render` and `kreach_update`: on every reachable state of the machine, the shown
    content is the DOM forest that `render` gives, and the DOM of every core instance after
    `update` (sec-flush, sec-instantiatefragment, the update semantics of chapters 09-16).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321-doc.
-/
import SvelteRender.Rows091321Doc
import SvelteRender.UpdateProofs
import SvelteRender.IntegRender

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Doc

open SvelteCore
open Lean.Grind
open Rows091321 Live Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## Shown content and selected content -/

/-- A node of the shown content (sec-instantiatefragment): the element of template node `id`, or
    the element that a `<svelte:element>` created for tag value `tag` (sec-createsvelteelement). -/
inductive Sh where
  | el (id : Nat) (kids : List Sh)
  | dyn (tag : Val) (kids : List Sh)

/-- **The content that the template selects for the values `σ`** (sec-instantiatefragment;
    if.select, key.initial, each.render, svelte-element.create, svelte-element.falsy): an
    element for each element; the content of an `#if` block when its value is truthy; the content
    of a `#key` block; the body of an each block once per element of its list; an element with
    the tag for a truthy tag of `<svelte:element>`. A nested `mount` and `later` content add no
    node to this component's DOM here (`DocT` excludes `later`). -/
def denL (σ : Nat → Val) : List UNode → List Sh
  | [] => []
  | .el id _ _ _ kT :: rT => Sh.el id (denL σ kT) :: denL σ rT
  | .ifb _ v kT :: rT => (if truthy (σ v) then denL σ kT else []) ++ denL σ rT
  | .keyb _ _ kT :: rT => denL σ kT ++ denL σ rT
  | .each _ v body :: rT => ((σ v).map (fun _ => denL σ body)).flatten ++ denL σ rT
  | .dyn _ v _ _ kT :: rT => (if truthy (σ v) then [Sh.dyn (σ v) (denL σ kT)] else []) ++ denL σ rT
  | .later _ :: rT => denL σ rT
  | .nested :: rT => denL σ rT

/-- **The shown content of a tree of the machine** (sec-outros: a unit being removed is not
    shown): the elements, the shown units of `#if` and `#key` blocks, the shown items of an each
    block in the order of the list `σ v` (sec-createeachblock step 3.g), and the element of each
    shown unit of a `<svelte:element>` with the tag of the unit. -/
def projL (σ : Nat → Val) : List UNode → List INode → List Sh
  | .el id _ _ _ kT :: rT, .el _ _ kids :: rest => Sh.el id (projL σ kT kids) :: projL σ rT rest
  | .ifb _ _ kT :: rT, .slot _ us :: rest => ((onU us).map (fun u => projL σ kT u.kids)).flatten ++ projL σ rT rest
  | .keyb _ _ kT :: rT, .slot _ us :: rest => ((onU us).map (fun u => projL σ kT u.kids)).flatten ++ projL σ rT rest
  | .each _ v body :: rT, .slot _ us :: rest =>
    ((σ v).map (fun k => match (onU us).find? (fun u => u.key == [k]) with
      | some u => projL σ body u.kids
      | none => [])).flatten ++ projL σ rT rest
  | .dyn _ _ _ _ kT :: rT, .slot _ us :: rest =>
    ((onU us).map (fun u => match u.kids with
      | [.el _ _ kids] => [Sh.dyn u.key (projL σ kT kids)]
      | _ => [])).flatten ++ projL σ rT rest
  | .nested :: rT, .slot _ _ :: rest => projL σ rT rest
  | _, _ => []

/-- **`DocL` makes the shown content the selected content.** -/
theorem doc_proj (σ : Nat → Val) : ∀ (ns : List UNode) (is : List INode), DocL σ ns is →
    projL σ ns is = denL σ ns
  | [], is, h => by simp only [DocL] at h; subst h; simp [projL, denL]
  | n :: ns, [], h => by cases n <;> simp [DocL] at h
  | .el id _ _ _ kT :: rT, .el _ _ kids :: rest, h => by
    simp only [DocL] at h
    simp only [projL, denL, doc_proj σ kT kids h.1, doc_proj σ rT rest h.2]
  | .ifb _ v kT :: rT, .slot _ us :: rest, h => by
    simp only [DocL] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [projL, denL, doc_proj σ rT rest h3]
    congr 1
    split
    · rename_i ht
      rw [ht] at h1
      obtain ⟨u, hu, -⟩ := List.map_eq_singleton_iff.mp (by simpa using h1)
      rw [hu] at h2 ⊢
      simp [doc_proj σ kT u.kids (h2 u (by simp))]
    · rename_i ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff] at h1
      simp [h1]
  | .keyb _ v kT :: rT, .slot _ us :: rest, h => by
    simp only [DocL] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [projL, denL, doc_proj σ rT rest h3]
    congr 1
    obtain ⟨u, hu, -⟩ := List.map_eq_singleton_iff.mp h1
    rw [hu] at h2 ⊢
    simp [doc_proj σ kT u.kids (h2 u (by simp))]
  | .each _ v body :: rT, .slot _ us :: rest, h => by
    simp only [DocL] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [projL, denL, doc_proj σ rT rest h3]
    congr 2
    apply List.map_congr_left
    intro k hk
    have hm : [k] ∈ (onU us).map IUnit.key := h1.symm.mem_iff.mp (List.mem_map.mpr ⟨k, hk, rfl⟩)
    obtain ⟨u0, hu0, hk0⟩ := List.mem_map.mp hm
    have hs : ((onU us).find? (fun u => u.key == [k])).isSome := by
      rw [List.find?_isSome]; exact ⟨u0, hu0, by simp [hk0]⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
    rw [hu]
    exact doc_proj σ body u.kids (h2 u (List.mem_of_find?_eq_some hu))
  | .dyn _ v _ _ kT :: rT, .slot _ us :: rest, h => by
    simp only [DocL] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [projL, denL, doc_proj σ rT rest h3]
    congr 1
    split
    · rename_i ht
      rw [ht] at h1
      obtain ⟨u, hu, hk⟩ := List.map_eq_singleton_iff.mp (by simpa using h1)
      rw [hu] at h2 ⊢
      obtain ⟨iid, ms, kids, hkids, hd⟩ := h2 u (by simp)
      simp [hkids, hk, doc_proj σ kT kids hd]
    · rename_i ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff] at h1
      simp [h1]
  | .nested :: rT, .slot _ us :: rest, h => by
    simp only [DocL] at h
    simp only [projL, denL, doc_proj σ rT rest h.2]
  | .el _ _ _ _ _ :: _, .slot _ _ :: _, h | .ifb _ _ _ :: _, .el _ _ _ :: _, h
  | .keyb _ _ _ :: _, .el _ _ _ :: _, h | .each _ _ _ :: _, .el _ _ _ :: _, h
  | .dyn _ _ _ _ _ :: _, .el _ _ _ :: _, h | .nested :: _, .el _ _ _ :: _, h
  | .later _ :: _, _ :: _, h => by simp [DocL] at h

/-- **The shown content of every reachable state depends only on the current values**
    (sec-flush, sec-outros, sec-updatebranchslot, sec-createeachblock): after `mount` and any
    sequence of flushes, animation frames and settlements of `later` content, while the boundary
    has not failed, the shown content of the tree is the content that the template selects for
    the current values, whatever the history of the outros. -/
theorem kreach_proj {U : UCtx F} (hT : DocT U.prog = true) {S : UState F} (h : KReach U S) (hf : S.failed = false) :
    projL S.var U.prog S.tree = denL S.var U.prog :=
  doc_proj S.var U.prog S.tree (kreach_doc U hT h hf).1

/-! ## The translation to the core language and `render` -/

section render
variable {V : Type} (nm : Nat → String) (varJs : Nat → Js) (tagOf : Val → String)

/-- The translation of the template of the machine to the core language of `render`
    (sec-annex-d-render-core): an element named `nm id` without attributes
    (sec-instantiateregularelement), `{#if x}` (sec-createifblock), `{#key x}`
    (sec-createkeyblock), `{#each x}` without context, index or key (sec-createeachblock; the
    DOM that `render` gives does not depend on the key apart from duplicate keys, which `KReach`
    excludes), `<svelte:element this={x}>` in the HTML namespace (sec-createsvelteelement), where
    `x` is `varJs v`. A nested `mount` renders into another target and `later` content is
    excluded (`DocT`); neither adds a node. -/
def trL : List UNode → List RNode
  | [] => []
  | .el id _ _ _ kT :: rT => .element .html (nm id) [] (trL kT) :: trL rT
  | .ifb _ v kT :: rT => .ifb (varJs v) (trL kT) [] :: trL rT
  | .keyb _ v kT :: rT => .key (varJs v) (trL kT) :: trL rT
  | .each _ v body :: rT => .each (varJs v) none none none (trL body) [] :: trL rT
  | .dyn _ v _ _ kT :: rT => .dynamic .html (varJs v) [] (trL kT) :: trL rT
  | .later _ :: rT => trL rT
  | .nested :: rT => trL rT

/-- The empty state of an element without attributes (sec-applyattribute, sec-classtokenset,
    sec-styledeclarations). -/
def edata0 : EData V := ⟨[], none, none, []⟩

mutual
/-- The DOM tree of a node of the shown content (markup.element.create, svelte-element.create:
    the namespace and the local name of the element that `<svelte:element>` creates for the tag
    `tagOf tag`, sec-createdynamicelement). -/
def toT : Sh → Tree V
  | .el id kids => .elem .html (nm id) edata0 (toTL kids)
  | .dyn tag kids => .elem (creationNs .html (tagOf tag)) (normTag (creationNs .html (tagOf tag)) (tagOf tag))
      edata0 (toTL kids)
/-- The DOM forest of shown content (sec-instantiatefragment). -/
def toTL : List Sh → List (Tree V)
  | [] => []
  | s :: ss => toT s :: toTL ss
end

theorem toTL_append (a b : List Sh) : toTL (V := V) nm tagOf (a ++ b) = toTL nm tagOf a ++ toTL nm tagOf b := by
  induction a with
  | nil => rfl
  | cons s ss ih => simp [toTL, ih]

theorem toTL_flatten : ∀ (l : List (List Sh)),
    toTL (V := V) nm tagOf l.flatten = (l.map (toTL nm tagOf)).flatten
  | [] => rfl
  | a :: l => by simp [toTL_append, toTL_flatten l]

/-- **The evaluation of the expressions of the translation agrees with the values `σ`** in scope
    `sc` (sec-annex-d-render-javascript), for the variables of the blocks of the template `ns`
    only, and for each block only what its algorithm reads of the value: for an `#if` block, a
    value whose ToBoolean is that of `σ v` (sec-createifblock, if.truthiness); for a `#key` block,
    any value (sec-createkeyblock compares keys only, and `render` creates the content once,
    key.initial); for an each block, a value whose list (sec-eachcollectiontolist) has as many
    elements as `σ v`; for a `<svelte:element>`, a value whose ToBoolean is that of `σ v` and
    which, when truthy, is the String `tagOf (σ v)` (sec-createsvelteelement steps 3.a and 3.b,
    svelte-element.create, svelte-element.falsy). So the JavaScript values may be booleans for
    `#if` blocks, arrays (or any iterable) for each blocks, numbers or any other value for `#key`
    blocks, and Strings for `<svelte:element>`. An oracle hypothesis: JavaScript evaluation is
    outside the model. -/
def VarsT (K : RCtx V) (sc : Scope V) (σ : Nat → Val) : List UNode → Prop
  | [] => True
  | .el _ _ _ _ kT :: rT => VarsT K sc σ kT ∧ VarsT K sc σ rT
  | .ifb _ v kT :: rT => (∃ w, K.eval sc (varJs v) = .ok w ∧ K.truthy w = truthy (σ v)) ∧
      VarsT K sc σ kT ∧ VarsT K sc σ rT
  | .keyb _ v kT :: rT => (∃ w, K.eval sc (varJs v) = .ok w) ∧ VarsT K sc σ kT ∧ VarsT K sc σ rT
  | .each _ v body :: rT => (∃ w xs, K.eval sc (varJs v) = .ok w ∧ K.list w = .ok xs ∧ xs.length = (σ v).length) ∧
      VarsT K sc σ body ∧ VarsT K sc σ rT
  | .dyn _ v _ _ kT :: rT => (∃ w, K.eval sc (varJs v) = .ok w ∧ K.truthy w = truthy (σ v) ∧
      (truthy (σ v) = true → K.string? w = some (tagOf (σ v)))) ∧ VarsT K sc σ kT ∧ VarsT K sc σ rT
  | .later _ :: rT => VarsT K sc σ rT
  | .nested :: rT => VarsT K sc σ rT

/-- The earlier, stronger form of the hypothesis: every variable, whatever its block, agrees in
    ToBoolean, list length and String at once (sec-annex-d-render-javascript). It implies `VarsT`
    for every template (`varsT_of_ok`); it is kept for the witness `ctx0`. -/
def VarsOK (K : RCtx V) (sc : Scope V) (σ : Nat → Val) : Prop :=
  ∀ v, ∃ w, K.eval sc (varJs v) = .ok w ∧ K.truthy w = truthy (σ v) ∧
    (∃ xs, K.list w = .ok xs ∧ xs.length = (σ v).length) ∧
    (truthy (σ v) = true → K.string? w = some (tagOf (σ v)))

theorem varsT_of_ok (K : RCtx V) (sc : Scope V) (σ : Nat → Val) (h : VarsOK varJs tagOf K sc σ) :
    ∀ ns : List UNode, VarsT varJs tagOf K sc σ ns
  | [] => by simp only [VarsT]
  | .el _ _ _ _ kT :: rT => by
    simp only [VarsT]; exact ⟨varsT_of_ok K sc σ h kT, varsT_of_ok K sc σ h rT⟩
  | .ifb _ v kT :: rT => by
    obtain ⟨w, hw, ht, -, -⟩ := h v
    simp only [VarsT]; exact ⟨⟨w, hw, ht⟩, varsT_of_ok K sc σ h kT, varsT_of_ok K sc σ h rT⟩
  | .keyb _ v kT :: rT => by
    obtain ⟨w, hw, -, -, -⟩ := h v
    simp only [VarsT]; exact ⟨⟨w, hw⟩, varsT_of_ok K sc σ h kT, varsT_of_ok K sc σ h rT⟩
  | .each _ v body :: rT => by
    obtain ⟨w, hw, -, ⟨xs, hxs, hl⟩, -⟩ := h v
    simp only [VarsT]; exact ⟨⟨w, xs, hw, hxs, hl⟩, varsT_of_ok K sc σ h body, varsT_of_ok K sc σ h rT⟩
  | .dyn _ v _ _ kT :: rT => by
    obtain ⟨w, hw, ht, -, hs⟩ := h v
    simp only [VarsT]; exact ⟨⟨w, hw, ht, hs⟩, varsT_of_ok K sc σ h kT, varsT_of_ok K sc σ h rT⟩
  | .later _ :: rT => by simp only [VarsT]; exact varsT_of_ok K sc σ h rT
  | .nested :: rT => by simp only [VarsT]; exact varsT_of_ok K sc σ h rT

variable (P : Prog) (K : RCtx V)

theorem noDecl_trL : ∀ (ns : List UNode), ∀ n ∈ trL nm varJs ns, Integ.NoDecl n
  | [], n, h => by simp [trL] at h
  | .el _ _ _ _ kT :: rT, n, h | .ifb _ _ kT :: rT, n, h | .keyb _ _ kT :: rT, n, h
  | .each _ _ kT :: rT, n, h | .dyn _ _ _ _ kT :: rT, n, h => by
    simp only [trL, List.mem_cons] at h
    rcases h with rfl | h
    · simp [Integ.NoDecl]
    · exact noDecl_trL rT n h
  | .later _ :: rT, n, h | .nested :: rT, n, h => by
    simp only [trL] at h
    exact noDecl_trL rT n h

theorem fragScope_trL (sc : Scope V) (ns : List UNode) : fragScope K sc (trL nm varJs ns) = .ok sc :=
  Integ.fragScope_noDecl K sc _ (noDecl_trL nm varJs ns)

theorem attrsOf_nil (spread : Bool) (sc : Scope V) : attrsOf K spread sc [] = .ok edata0 := by
  simp [attrsOf, classState, styleState, edata0, bind, Except.bind, pure, Except.pure]

theorem itemScopes (sc : Scope V) : ∀ (xs : List V) (i : Nat),
    (indexed xs i).mapM (fun (p : V × Nat) => itemScope K sc none none p.1 p.2) = .ok (xs.map (fun _ => sc))
  | [], i => rfl
  | x :: xs, i => by
    simp only [indexed, List.mapM_cons, itemScopes sc xs (i + 1)]
    simp [itemScope, valBinds, bind, Except.bind, pure, Except.pure]

theorem mapR_const {α β : Type} (f : α → R V β) (b : β) (l : List α) (h : ∀ a ∈ l, f a = .ok b) :
    mapR f l = .ok (l.map (fun _ => b)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [mapR, h a (by simp), ih (fun a' ha' => h a' (by simp [ha'])), bind, Except.bind, pure, Except.pure,
      List.map_cons]

/-- **`render` gives the DOM of the selected content** (sec-instantiatefragment,
    sec-createifblock, sec-createkeyblock, sec-createeachblock, sec-createsvelteelement): for
    every recursion `call` (no component or snippet is rendered), the translation of a template
    renders to the DOM forest of `denL σ`, when the evaluation agrees with `σ` for the blocks of
    the template (`VarsT`). -/
theorem rList_tr (call : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V) (σ : Nat → Val) :
    ∀ ns : List UNode, DocT ns = true → VarsT varJs tagOf K sc σ ns →
      rList P K call sc (trL nm varJs ns) = .ok (toTL nm tagOf (denL σ ns))
  | [], _, _ => by simp [trL, rList, denL, toTL, pure, Except.pure]
  | .el id _ _ _ kT :: rT, hT, hv => by
    simp only [DocT, Bool.and_eq_true] at hT
    simp only [VarsT] at hv
    simp only [trL, rList, rNode, attrsOf_nil, fragScope_trL, rList_tr call sc σ kT hT.1 hv.1,
      rList_tr call sc σ rT hT.2 hv.2, bind, Except.bind, pure, Except.pure, denL, toTL, toT, List.singleton_append]
  | .ifb _ v kT :: rT, hT, hv => by
    simp only [DocT, Bool.and_eq_true] at hT
    simp only [VarsT] at hv
    obtain ⟨⟨w, hw, ht⟩, hk, hr⟩ := hv
    have h0 : fragScope K sc ([] : List RNode) = .ok sc := Integ.fragScope_noDecl K sc [] (by simp)
    cases htv : truthy (σ v)
    · simp only [trL, rList, rNode, hw, ht, htv, fragScope_trL, h0, bind, Except.bind, pure, Except.pure, denL,
        toTL_append, rList_tr call sc σ rT hT.2 hr, Bool.false_eq_true, ↓reduceIte]
      simp [rList, toTL]
    · simp only [trL, rList, rNode, hw, ht, htv, fragScope_trL, h0, bind, Except.bind, pure, Except.pure, denL,
        toTL_append, rList_tr call sc σ rT hT.2 hr, rList_tr call sc σ kT hT.1 hk, ↓reduceIte]
  | .keyb _ v kT :: rT, hT, hv => by
    simp only [DocT, Bool.and_eq_true] at hT
    simp only [VarsT] at hv
    obtain ⟨⟨w, hw⟩, hk, hr⟩ := hv
    simp only [trL, rList, rNode, hw, fragScope_trL, bind, Except.bind, pure, Except.pure, denL,
      toTL_append, rList_tr call sc σ rT hT.2 hr, rList_tr call sc σ kT hT.1 hk]
  | .each _ v body :: rT, hT, hv => by
    simp only [DocT, Bool.and_eq_true] at hT
    simp only [VarsT] at hv
    obtain ⟨⟨w, xs, hw, hxs, hlen⟩, hbv, hr⟩ := hv
    have hb := rList_tr call sc σ body (flat_docT body hT.1) hbv
    have h0 : fragScope K sc ([] : List RNode) = .ok sc := Integ.fragScope_noDecl K sc [] (by simp)
    cases xs with
    | nil =>
      have : (σ v) = [] := by rw [← List.length_eq_zero_iff, ← hlen]; rfl
      simp only [trL, rList, rNode, hw, hxs, itemScopes, eachKeys, hasDup, bind, Except.bind, pure,
        Except.pure, denL, toTL_append, rList_tr call sc σ rT hT.2 hr, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_nil, h0, this]
      simp [rList, toTL]
    | cons x xs' =>
      simp only [trL, rList, rNode, hw, hxs, itemScopes, eachKeys, hasDup, bind, Except.bind, pure,
        Except.pure, denL, toTL_append, rList_tr call sc σ rT hT.2 hr, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_cons, toTL_flatten, List.map_map]
      rw [mapR_const _ (toTL nm tagOf (denL σ body))]
      · simp only [List.map_const', List.length_replicate, Except.ok.injEq, hlen, List.map_map]
        congr 2
        simp [Function.comp_def, List.map_const']
      · intro a ha
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
        simp only [fragScope_trL, hb]
  | .dyn _ v _ _ kT :: rT, hT, hv => by
    simp only [DocT, Bool.and_eq_true] at hT
    simp only [VarsT] at hv
    obtain ⟨⟨w, hw, ht, hs⟩, hk, hr⟩ := hv
    cases htv : truthy (σ v)
    · simp only [trL, rList, rNode, hw, ht, htv, bind, Except.bind, pure, Except.pure, denL, toTL_append,
        rList_tr call sc σ rT hT.2 hr, Bool.false_eq_true, ↓reduceIte]
      simp [toTL]
    · simp only [trL, rList, rNode, hw, ht, htv, bind, Except.bind, pure, Except.pure, denL, toTL_append,
        rList_tr call sc σ rT hT.2 hr, ↓reduceIte, hs htv, attrsOf_nil, fragScope_trL,
        rList_tr call sc σ kT hT.1 hk, toTL, toT, List.singleton_append]
  | .later _ :: _, hT, _ => by simp [DocT] at hT
  | .nested :: rT, hT, hv => by
    simp only [DocT] at hT
    simp only [VarsT] at hv
    simp only [trL, denL, rList_tr call sc σ rT hT hv]

/-- `render` of a translation (sec-instantiatefragment). -/
theorem render_tr (n : Nat) (sc : Scope V) (σ : Nat → Val)
    (ns : List UNode) (hT : DocT ns = true) (hv : VarsT varJs tagOf K sc σ ns) :
    render P K (n + 1) sc (trL nm varJs ns) = .ok (toTL nm tagOf (denL σ ns)) := by
  simp only [render, fragScope_trL, bind, Except.bind]
  exact rList_tr nm varJs tagOf P K _ sc σ ns hT hv

/-- **The shown content of the machine is the DOM that `render` gives** (sec-instantiatefragment,
    sec-flush): on every reachable state whose boundary has not failed, for an evaluation that
    agrees with the current values, `render` of the translation of the template gives the DOM
    forest of the shown content of the tree. -/
theorem kreach_render {U : UCtx F} (hT : DocT U.prog = true) {S : UState F} (h : KReach U S)
    (hf : S.failed = false) (n : Nat) (sc : Scope V) (hv : VarsT varJs tagOf K sc S.var U.prog) :
    render P K (n + 1) sc (trL nm varJs U.prog) = .ok (toTL nm tagOf (projL S.var U.prog S.tree)) := by
  rw [kreach_proj hT h hf]
  exact render_tr nm varJs tagOf P K n sc S.var U.prog hT hv

/-- **The shown content of the machine is the DOM after `update`** (sec-flush, the update
    semantics of chapters 09-16): on every reachable state whose boundary has not failed, every
    well-formed healthy instance of the translation, updated in a scope whose evaluation agrees
    with the current values, shows the DOM forest of the shown content of the tree. -/
theorem kreach_update {U : UCtx F} (hT : DocT U.prog = true) {S : UState F} (h : KReach U S)
    (hf : S.failed = false) (g n : Nat) (p : List Nat) (sc : Scope V) (hv : VarsT varJs tagOf K sc S.var U.prog)
    (is : List (Inst V)) (hw : WFs P (trL nm varJs U.prog) is) (hh : Inst.healthyL is = true) :
    (update P K g (n + 1) p sc (trL nm varJs U.prog) is).map Inst.viewL =
      .ok (toTL nm tagOf (projL S.var U.prog S.tree)) := by
  rw [update_view P K g (n + 1) p sc _ is hw hh]
  exact kreach_render nm varJs tagOf P K hT h hf n sc hv

end render

/-! ## The oracle hypothesis is satisfiable -/

/-- An expression that reads variable `v` (its span starts at `v`; sec-annex-d-render-javascript). -/
def varJs0 (v : Nat) : Js := ⟨.expression, ⟨v, v⟩, ""⟩

/-- An evaluation (sec-annex-d-render-javascript) in which `varJs0 v` evaluates to `σ v` itself (values are the values of the
    machine; ToBoolean is `truthy`, the list of a value its elements, the String of a value its
    printed form). It shows that `VarsOK` is not vacuous. -/
def ctx0 (σ : Nat → Val) : RCtx Val where
  eval _ e := .ok (σ e.span.start)
  text _ := .ok ""
  truthy := truthy
  nullish _ := false
  string? w := some (toString w)
  list w := .ok (w.map (fun n => [n]))
  bind _ _ _ := .ok []
  bindParams _ _ _ := .ok []
  sameValueZero a b := a == b
  strictEq a b := a == b
  isUndefined _ := false
  classOf _ _ := .ok none
  awaitState _ := .ok .pending
  index i := [i]
  ofString _ := []
  true_ := [1]
  undefined := []
  duplicateKey := []
  reset := []

theorem varsOK_ctx0 (σ : Nat → Val) (sc : Scope Val) : VarsOK varJs0 (fun w => toString w) (ctx0 σ) sc σ := by
  intro v
  exact ⟨σ v, rfl, rfl, ⟨_, rfl, by simp⟩, fun _ => rfl⟩

/-- Values that behave as the JavaScript values of the generated tests
    (sec-annex-d-render-javascript, sec-annex-d-render-rows-091321-doc-render): booleans for
    `#if` blocks, numbers for `#key` blocks, arrays of numbers for each blocks, Strings and `null`
    for `<svelte:element>`. -/
inductive JV where
  | bool (b : Bool)
  | num (n : Nat)
  | arr (xs : List Nat)
  | str (s : String)
  | null
  deriving DecidableEq

/-- ToBoolean of these values (if.truthiness, svelte-element.falsy). -/
def JV.toBoolean : JV → Bool
  | .bool b => b
  | .num n => n != 0
  | .arr _ => true
  | .str s => s != ""
  | .null => false

/-- An evaluation in which `varJs0 v` evaluates to `ρ v`, with ToBoolean of JavaScript, a String
    only for a String (sec-createsvelteelement), and the elements of an array as its list
    (sec-eachcollectiontolist). -/
def ctxJ (ρ : Nat → JV) : RCtx JV where
  eval _ e := .ok (ρ e.span.start)
  text _ := .ok ""
  truthy := JV.toBoolean
  nullish w := w == .null
  string? w := match w with
    | .str s => some s
    | _ => none
  list w := match w with
    | .arr xs => .ok (xs.map JV.num)
    | _ => .ok []
  bind _ _ _ := .ok []
  bindParams _ _ _ := .ok []
  sameValueZero a b := a == b
  strictEq a b := a == b
  isUndefined _ := false
  classOf _ _ := .ok none
  awaitState _ := .ok .pending
  index i := .num i
  ofString s := .str s
  true_ := .bool true
  undefined := .null
  duplicateKey := .null
  reset := .null

/-- A template with each kind of block: `{#if v0}<p>{#key v1}<p></p>{/key}</p>{/if}`,
    `{#each v2 as k (k)}<p></p>{/each}` and `<svelte:element this={v3}></svelte:element>`
    (sec-createifblock, sec-createkeyblock, sec-createeachblock, sec-createsvelteelement). -/
def exT : List UNode :=
  [.ifb 0 0 [.el 1 [] none none [.keyb 1 1 [.el 2 [] none none []]]], .each 2 2 [.el 3 [] none none []],
   .dyn 3 3 [] none []]

/-- The JavaScript values `true`, `0`, `[1, 2]` and `"div"` (sec-annex-d-render-javascript). -/
def exRho : Nat → JV
  | 0 => .bool true
  | 1 => .num 0
  | 2 => .arr [1, 2]
  | 3 => .str "div"
  | _ => .null

/-- The values of the machine for them (the generated tests use the same encoding;
    sec-annex-d-render-rows-091321-doc-render). -/
def exSigma : Nat → Val
  | 0 => [1]
  | 1 => [0]
  | 2 => [1, 2]
  | 3 => [1]
  | _ => []

/-- The tag names of the machine's tag values (sec-createsvelteelement step 3.a). -/
def exTag (w : Val) : String := if w = [1] then "div" else ""

/-- **`VarsT` holds for JavaScript values that the earlier hypothesis `VarsOK` rejects**: with
    `true` for `#if`, `0` for `#key` (whose ToBoolean is false while the key `[0]` of the machine
    is truthy), an array for the each block and a String for `<svelte:element>`, `VarsT` holds for
    the template and `VarsOK` does not (`#key` reads no ToBoolean, sec-createkeyblock). -/
theorem varsT_exT (sc : Scope JV) :
    VarsT varJs0 exTag (ctxJ exRho) sc exSigma exT ∧ ¬ VarsOK varJs0 exTag (ctxJ exRho) sc exSigma := by
  refine ⟨?_, ?_⟩
  · simp [exT, VarsT, ctxJ, varJs0, exRho, exSigma, exTag, JV.toBoolean, truthy]
  · intro h
    obtain ⟨w, hw, ht, -⟩ := h 1
    cases hw
    exact absurd ht (by decide)

/-- **`render` gives the selected content for these JavaScript values** (`render_tr`): the `<p>`
    of the `#if`, the `<p>` of the `#key` inside it, two items and a `<div>`. -/
theorem render_exT (nm : Nat → String) (P : Prog) (n : Nat) (sc : Scope JV) :
    render P (ctxJ exRho) (n + 1) sc (trL nm varJs0 exT) = .ok (toTL nm exTag (denL exSigma exT)) :=
  render_tr nm varJs0 exTag P (ctxJ exRho) n sc exSigma exT (by simp [exT, DocT, FlatL]) (varsT_exT sc).1

end Doc
end MotionU
end SvelteRender
