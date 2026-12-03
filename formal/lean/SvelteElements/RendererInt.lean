/-
  Annex D.12 (SvelteElements): renderer programs derived from the client model of the compiler
  (sec-annex-d-elements-rint).

  `mountList` and `unmountProg` (`RendererExtTemplates.lean`) are one admissible sequence of calls
  for templates written by hand (`TNode`). This file derives the templates from the client model
  `SvelteRender`: an instance of the client model (its elements with their attributes and
  listeners, its texts, and the content of its blocks) is compiled to the template `tOfInstL`,
  mounted with `mountList`, and destroyed by the model's destruction program, which removes the
  top-level nodes that the mount created (`topsL`). The update of the attributes of an element is
  the program `attrPatch` from the attributes of the element's instance before an update to
  those that `SvelteRender.update` computes for it (`uNode_element`, `uNode_dynamic_same`).

  * `listenerCalls_mountList`: the listener calls of a mount program are exactly those of the
    event attributes of its elements, all additions (`addsL`), followed by those of the
    continuation (renderer.event.listener).
  * `compiled_mount_destroy`, `compiled_destroy_keeps_listeners`: the model's destruction program
    for the derived template calls no `removeEventListener` (renderer.event.no-remove-on-destroy).
    This holds by construction of that program (`unmountProg` only removes nodes); the theorems
    do not derive the destruction from the client model, and destruction of block content during
    an update is not covered.
  * `attrPatch_update`, `attrPatch_update_dyn`: on the reference store, the update program of an
    element that shows the attributes of its instance leaves exactly the attributes that
    `SvelteRender.update` computes for the kept element (attr.runtime.update,
    renderer.attr.nullish).

  The values are the Strings of the client model (`EData.attrs`): a value is passed as is
  (renderer.attr.value-as-is) only when it is a String. Spread attributes are not part of the
  core language; `svelte:element` uses the per-name rules of an element with a spread.
-/
import SvelteElements.RendererExtTemplates
import SvelteRender.Basic
import SvelteRender.Semantics
import SvelteRender.Identity

namespace SvelteElements.Ext

open SvelteElements

set_option linter.unusedSectionVars false

/-! ## Templates derived from the client model -/

section compile
variable {V : Type}

/-- The listeners of an element of the client model as event attributes of a template
    (renderer.event.listener): type, `capture` false, and the position of the listener as its
    identity (sec-annex-d-elements-rint). -/
def lisOf (ls : List (String × V)) : List (String × Bool × Nat) :=
  (List.range ls.length).zip ls |>.map (fun p => (p.2.1, false, p.1))

mutual
/-- The template that the client model's instance of a node compiles to
    (sec-custom-renderer-nodes, sec-annex-d-elements-rint): a text, an element with its
    attributes (the content attributes of the client model, as Strings) and listeners, or the
    content of a block, a component, a render tag or a boundary, in order. `{@html}` content is
    left out (it is not rendered through a renderer, sec-custom-renderer-static-semantics). -/
def tOfInst : SvelteRender.Inst V → List (TNode String)
  | .text _ s => [.text s]
  | .raw _ _ _ => []
  | .elem _ _ tag d cs => [.elem tag d.attrs (lisOf d.listeners) (tOfInstL cs)]
  | .none => []
  | .ifb _ c => tOfInstL c
  | .each items _ fb => tOfInstL items ++ tOfInstL fb
  | .item _ c => tOfInstL c
  | .key _ c => tOfInstL c
  | .await _ c => tOfInstL c
  | .call _ c => tOfInstL c
  | .comp c => tOfInstL c
  | .dyn _ c => tOfInstL c
  | .boundary _ c => tOfInstL c

/-- `tOfInst` of each instance of a list, in order (sec-annex-d-elements-rint). -/
def tOfInstL : List (SvelteRender.Inst V) → List (TNode String)
  | [] => []
  | x :: xs => tOfInst x ++ tOfInstL xs
end

mutual
/-- The number of listeners of an instance (renderer.event.listener). -/
def lisCount : SvelteRender.Inst V → Nat
  | .elem _ _ _ d cs => d.listeners.length + lisCountL cs
  | .ifb _ c => lisCountL c
  | .each items _ fb => lisCountL items + lisCountL fb
  | .item _ c => lisCountL c
  | .key _ c => lisCountL c
  | .await _ c => lisCountL c
  | .call _ c => lisCountL c
  | .comp c => lisCountL c
  | .dyn _ c => lisCountL c
  | .boundary _ c => lisCountL c
  | _ => 0

/-- `lisCount` of a list of instances (renderer.event.listener). -/
def lisCountL : List (SvelteRender.Inst V) → Nat
  | [] => 0
  | x :: xs => lisCount x + lisCountL xs
end

end compile

/-! ## The listener calls of a mount program -/

mutual
/-- The number of variables that mounting a template node binds (sec-annex-d-elements-rint). -/
def sizeT {V : Type} : TNode V → Nat
  | .text _ => 1
  | .elem _ _ _ cs => 1 + sizeL cs

/-- `sizeT` of a list (sec-annex-d-elements-rint). -/
def sizeL {V : Type} : List (TNode V) → Nat
  | [] => 0
  | t :: ts => sizeT t + sizeL ts
end

mutual
/-- The `addEventListener` calls of mounting a template node when `len` variables are bound
    (renderer.event.listener): for an element, one per event attribute on its own variable, then
    those of its children. -/
def addsT {V : Type} : TNode V → Nat → List (Bool × Nat × String × Bool × Nat)
  | .text _, _ => []
  | .elem _ _ evs cs, len => evs.map (fun e => (true, len, e.1, e.2.1, e.2.2)) ++ addsL cs (len + 1)

/-- `addsT` of a list, each node after the variables of the previous ones. -/
def addsL {V : Type} : List (TNode V) → Nat → List (Bool × Nat × String × Bool × Nat)
  | [], _ => []
  | t :: ts, len => addsT t len ++ addsL ts (len + sizeT t)
end

mutual
/-- **The listener calls of a mount program** (renderer.event.listener,
    sec-annex-d-elements-rint): mounting a node adds the listeners of its event attributes, then
    the continuation runs with the variables of the node bound. -/
theorem listenerCalls_mountNode {V E : Type} (p : Nat) :
    ∀ (t : TNode V) (len : Nat) (k : Nat → XProg V E),
      listenerCalls (mountNode p t len k) = addsT t len ++ listenerCalls (k (len + sizeT t))
  | .text _, len, k => by simp [mountNode, listenerCalls, addsT, sizeT]
  | .elem name as evs cs, len, k => by
    simp only [mountNode, listenerCalls, attrsProg_calls, evsProg_calls]
    rw [listenerCalls_mountList len cs (len + 1)]
    simp only [listenerCalls, addsT, sizeT, List.append_assoc, Nat.add_assoc]

/-- **The listener calls of mounting a list** (renderer.event.listener). -/
theorem listenerCalls_mountList {V E : Type} (p : Nat) :
    ∀ (ts : List (TNode V)) (len : Nat) (k : Nat → XProg V E),
      listenerCalls (mountList p ts len k) = addsL ts len ++ listenerCalls (k (len + sizeL ts))
  | [], len, k => by simp [mountList, addsL, sizeL]
  | t :: ts, len, k => by
    simp only [mountList]
    rw [listenerCalls_mountNode p t len, listenerCalls_mountList p ts (len + sizeT t)]
    simp only [addsL, sizeL, List.append_assoc, Nat.add_assoc]
end

mutual
theorem addsT_add {V : Type} : ∀ (t : TNode V) (len : Nat), ∀ c ∈ addsT t len, c.1 = true
  | .text _, _, c, h => by simp [addsT] at h
  | .elem _ _ evs cs, len, c, h => by
    simp only [addsT, List.mem_append, List.mem_map] at h
    rcases h with ⟨e, _, rfl⟩ | h
    · rfl
    · exact addsL_add cs (len + 1) c h

theorem addsL_add {V : Type} : ∀ (ts : List (TNode V)) (len : Nat), ∀ c ∈ addsL ts len, c.1 = true
  | [], _, c, h => by simp [addsL] at h
  | t :: ts, len, c, h => by
    simp only [addsL, List.mem_append] at h
    rcases h with h | h
    · exact addsT_add t len c h
    · exact addsL_add ts _ c h
end

/-- The number of event attributes of a template (renderer.event.listener). -/
def evCountL {V : Type} (ts : List (TNode V)) (len : Nat) : Nat := (addsL ts len).length

theorem lisOf_length {V : Type} (ls : List (String × V)) : (lisOf ls).length = ls.length := by
  simp [lisOf]

theorem addsL_append {V : Type} : ∀ (a b : List (TNode V)) (len : Nat),
    (addsL (a ++ b) len).length = (addsL a len).length + (addsL b (len + sizeL a)).length
  | [], b, len => by simp [addsL, sizeL]
  | t :: a, b, len => by
    simp only [List.cons_append, addsL, List.length_append, addsL_append a b (len + sizeT t), sizeL]
    rw [show len + sizeT t + sizeL a = len + (sizeT t + sizeL a) by omega]
    omega

mutual
theorem adds_count {V : Type} : ∀ (x : SvelteRender.Inst V) (len : Nat),
    (addsL (tOfInst x) len).length = lisCount x
  | .text _ _, _ => by simp [tOfInst, addsL, addsT, lisCount]
  | .raw _ _ _, _ => by simp [tOfInst, addsL, lisCount]
  | .elem _ _ _ d cs, len => by
    simp [tOfInst, addsL, addsT, lisCount, lisOf_length, adds_countL cs (len + 1)]
  | .none, _ => by simp [tOfInst, addsL, lisCount]
  | .ifb _ c, len => by simp [tOfInst, lisCount, adds_countL c len]
  | .each items _ fb, len => by
    simp [tOfInst, lisCount, addsL_append, adds_countL items len, adds_countL fb]
  | .item _ c, len => by simp [tOfInst, lisCount, adds_countL c len]
  | .key _ c, len => by simp [tOfInst, lisCount, adds_countL c len]
  | .await _ c, len => by simp [tOfInst, lisCount, adds_countL c len]
  | .call _ c, len => by simp [tOfInst, lisCount, adds_countL c len]
  | .comp c, len => by simp [tOfInst, lisCount, adds_countL c len]
  | .dyn _ c, len => by simp [tOfInst, lisCount, adds_countL c len]
  | .boundary _ c, len => by simp [tOfInst, lisCount, adds_countL c len]

theorem adds_countL {V : Type} : ∀ (xs : List (SvelteRender.Inst V)) (len : Nat),
    (addsL (tOfInstL xs) len).length = lisCountL xs
  | [], _ => by simp [tOfInstL, addsL, lisCountL]
  | x :: xs, len => by
    simp [tOfInstL, lisCountL, addsL_append, adds_count x len, adds_countL xs]
end

/-- The variables of the top-level nodes of a template mounted when `len` variables are bound
    (renderer.mount.unmount): what the destruction removes. -/
def topsL {V : Type} : List (TNode V) → Nat → List Nat
  | [], _ => []
  | t :: ts, len => len :: topsL ts (len + sizeT t)

/-- **The mount and destruction programs of an instance of the client model**
    (renderer.event.listener, renderer.event.no-remove-on-destroy, renderer.mount.unmount;
    sec-annex-d-elements-rint): for any instance `is` of the client model (for example one that
    `SvelteRender.mount` creates; the theorem does not use how it was created), mounting the
    derived template and then running the model's destruction program (removing its top-level
    nodes) makes one `addEventListener` call for each listener of the instance and no
    `removeEventListener` call. The absence of `removeEventListener` holds by construction of
    the model's destruction program (`unmountProg` only removes nodes). -/
theorem compiled_mount_destroy {V E : Type} (p len : Nat) (is : List (SvelteRender.Inst V)) :
    let prog : XProg String E := mountList p (tOfInstL is) len
      (fun _ => unmountProg (topsL (tOfInstL is) len))
    (listenerCalls prog).all (fun c => c.1) = true ∧ (listenerCalls prog).length = lisCountL is := by
  simp only
  rw [listenerCalls_mountList, unmount_listenerCalls, List.append_nil]
  refine ⟨?_, adds_countL is len⟩
  simp only [List.all_eq_true]
  exact fun c hc => by simpa using addsL_add _ len c hc

/-- **The model's destruction keeps the listeners, for every renderer**
    (renderer.event.no-remove-on-destroy, renderer.mount.unmount; sec-annex-d-elements-rint):
    `unmount_keeps_listeners` for the top-level nodes of the template derived from the instance
    `is`: for every renderer that satisfies the contract, removing them (valid removals, as the
    reference checks) records no outcome and leaves the registered listeners as they were. -/
theorem compiled_destroy_keeps_listeners {V N S E : Type} [DecidableEq N]
    (R : XRenderer String S N E) (L : XLawful R) (is : List (SvelteRender.Inst V)) (len : Nat)
    (s : S) (env : List N) (B : XRef String) (hs : L.inv s) (hc : XCorr env (L.abs s) (L.labs s) B)
    (B' : XRef String) (len' : Nat) (e : Option E)
    (h : execRefX (unmountProg (topsL (tOfInstL is) len)) B env.length [] = some (B', len', e, [])) :
    (execX R (koOf L) (unmountProg (topsL (tOfInstL is) len)) s env).tr = [] ∧
      L.labs (execX R (koOf L) (unmountProg (topsL (tOfInstL is) len)) s env).st = L.labs s := by
  obtain ⟨-, h1, -, h2⟩ := unmount_keeps_listeners R L _ s env B hs hc B' len' e h
  exact ⟨h1, h2⟩

/-! ## Attribute updates as programs -/

/-- The calls that change the attributes of element `x` from `old` to `new`
    (attr.runtime.update, renderer.attr.nullish, sec-annex-d-elements-rint): `setAttribute` for
    each attribute of `new`, then `removeAttribute` for each attribute of `old` that `new` does
    not have (a value that became nullish, attr.runtime.nullish-removed). Every value of `new` is
    set again, so every changed value is re-applied (attr.runtime.update); whether an unchanged
    value is set again is implementation-defined for custom renderers
    (sec-annex-e-custom-renderers-list, sec-custom-renderer-attributes). The values are the Strings of the client model
    (`EData.attrs`). -/
def attrPatch {E : Type} (x : Nat) (old new : List (String × String)) (next : XProg String E) :
    XProg String E :=
  let rems := old.filter (fun p => (getAttr p.1 new).isNone)
  attrsProg x new (rems.foldr (fun p acc => .removeAttribute x p.1 acc) next)

theorem getAttr_setAttr {V : Type} (k j : String) (v : V) :
    ∀ (l : List (String × V)), getAttr j (setAttr k v l) = if j = k then some v else getAttr j l
  | [] => by
    by_cases h : j = k
    · subst h; simp [setAttr, getAttr]
    · have h' : ¬ k = j := fun e => h e.symm
      simp [setAttr, getAttr, h, h']
  | (k', v') :: l => by
    by_cases hk : k' = k
    · subst hk
      by_cases h : j = k'
      · subst h; simp [setAttr, getAttr]
      · have h' : ¬ k' = j := fun e => h e.symm
        simp [setAttr, getAttr, h, h']
    · simp only [setAttr, hk, ite_false, getAttr]
      by_cases h1 : k' = j
      · subst h1
        have h' : ¬ k' = k := hk
        simp [h']
      · simp only [h1, ite_false]; exact getAttr_setAttr k j v l

theorem getAttr_remAttr {V : Type} (k j : String) :
    ∀ (l : List (String × V)), getAttr j (remAttr k l) = if j = k then none else getAttr j l
  | [] => by simp [remAttr, getAttr]
  | (k', v') :: l => by
    by_cases hk : k' = k
    · subst hk
      simp only [remAttr, ite_true, getAttr_remAttr k' j l, getAttr]
      by_cases h : j = k'
      · simp [h]
      · have h' : ¬ k' = j := fun e => h e.symm
        simp [h, h']
    · simp only [remAttr, hk, ite_false, getAttr]
      by_cases h1 : k' = j
      · subst h1; simp [hk]
      · simp only [h1, ite_false]; exact getAttr_remAttr k j l

/-- The attributes of a kind, as a list (sec-annex-d-elements-store). -/
def kAttrs {V : Type} : Kind V → List (String × V)
  | .element _ as => as
  | _ => []

theorem setAttrs_ref {E : Type} (x : Nat) :
    ∀ (sets : List (String × String)) (next : XProg String E) (B : XRef String) (len : Nat)
      (τ : List (Out String E)) (r : Rec Nat String) (name : String) (as : List (String × String)),
      B.1 x = some r → r.kind = .element name as →
      ∃ as', execRefX (attrsProg x sets next) B len τ =
        execRefX next (B.1.upd x (fun r => { r with kind := .element name as' }), B.2) len τ ∧
        ∀ j, getAttr j as' = match getAttr j sets.reverse with
          | some v => some v
          | none => getAttr j as
  | [], next, B, len, τ, r, name, as, hx, hk => by
    refine ⟨as, ?_, fun j => by simp [getAttr]⟩
    simp only [attrsProg]
    congr 1
    have : B.1.upd x (fun r => { r with kind := .element name as }) = B.1 := by
      funext m
      simp only [Store.upd]
      split
      · rename_i hm; subst hm; rw [hx]; simp only [Option.map_some]; rw [← hk]
      · rfl
    rw [this]
  | (k, v) :: sets, next, B, len, τ, r, name, as, hx, hk => by
    simp only [attrsProg, execRefX]
    have ht : B.1.hasType x [.element] = true := by simp [Store.hasType, hx, hk, Kind.type]
    simp only [ht, ite_true]
    have hx' : (B.1.setAttribute x k v) x = some { r with kind := .element name (setAttr k v as) } := by
      simp [Store.setAttribute, Store.upd, hx, hk, Kind.withAttr]
    obtain ⟨as', h1, h2⟩ := setAttrs_ref x sets next (B.1.setAttribute x k v, B.2) len τ
      { r with kind := .element name (setAttr k v as) } name (setAttr k v as) hx' rfl
    refine ⟨as', ?_, ?_⟩
    · rw [h1]
      congr 2
      funext m
      simp only [Store.upd, Store.setAttribute]
      split
      · rename_i hm; subst hm; simp [hx]
      · rfl
    · intro j
      rw [h2 j]
      simp only [List.reverse_cons]
      cases hj : getAttr j sets.reverse with
      | some w =>
        have : getAttr j (sets.reverse ++ [(k, v)]) = some w := by
          rw [getAttr_append_some hj]
        simp [this]
      | none =>
        rw [getAttr_append_none hj, getAttr_setAttr]
        by_cases h : j = k
        · subst h; simp [getAttr]
        · have h' : ¬ k = j := fun e => h e.symm
          simp [getAttr, h, h']
where
  getAttr_append_some {j : String} {l : List (String × String)} {w : String} (h : getAttr j l = some w)
      {r : List (String × String)} : getAttr j (l ++ r) = some w := by
    induction l with
    | nil => cases h
    | cons p l ih =>
      obtain ⟨a, b⟩ := p
      simp only [getAttr] at h
      simp only [List.cons_append, getAttr]
      split at h
      · rename_i ha; simp [ha, h]
      · rename_i ha; simp [ha, ih h]
  getAttr_append_none {j : String} {l : List (String × String)} (h : getAttr j l = none)
      {r : List (String × String)} : getAttr j (l ++ r) = getAttr j r := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨a, b⟩ := p
      simp only [getAttr] at h
      simp only [List.cons_append, getAttr]
      split at h
      · cases h
      · rename_i ha; simp [ha, ih h]

theorem remsRef {E : Type} (x : Nat) :
    ∀ (rems : List (String × String)) (next : XProg String E) (B : XRef String) (len : Nat)
      (τ : List (Out String E)) (r : Rec Nat String) (name : String) (as : List (String × String)),
      B.1 x = some r → r.kind = .element name as →
      ∃ as', execRefX (rems.foldr (fun p acc => .removeAttribute x p.1 acc) next) B len τ =
        execRefX next (B.1.upd x (fun r => { r with kind := .element name as' }), B.2) len τ ∧
        ∀ j, getAttr j as' = if rems.any (fun p => p.1 == j) then none else getAttr j as
  | [], next, B, len, τ, r, name, as, hx, hk => by
    refine ⟨as, ?_, fun j => by simp⟩
    simp only [List.foldr]
    congr 1
    have : B.1.upd x (fun r => { r with kind := .element name as }) = B.1 := by
      funext m
      simp only [Store.upd]
      split
      · rename_i hm; subst hm; rw [hx]; simp only [Option.map_some]; rw [← hk]
      · rfl
    rw [this]
  | (k, v) :: rems, next, B, len, τ, r, name, as, hx, hk => by
    simp only [List.foldr, execRefX]
    have ht : B.1.hasType x [.element] = true := by simp [Store.hasType, hx, hk, Kind.type]
    simp only [ht, ite_true]
    have hx' : (B.1.removeAttribute x k) x = some { r with kind := .element name (remAttr k as) } := by
      simp [Store.removeAttribute, Store.upd, hx, hk, Kind.withoutAttr]
    obtain ⟨as', h1, h2⟩ := remsRef x rems next (B.1.removeAttribute x k, B.2) len τ
      { r with kind := .element name (remAttr k as) } name (remAttr k as) hx' rfl
    refine ⟨as', ?_, ?_⟩
    · rw [h1]
      congr 2
      funext m
      simp only [Store.upd, Store.removeAttribute]
      split
      · rename_i hm; subst hm; simp [hx]
      · rfl
    · intro j
      rw [h2 j, getAttr_remAttr]
      by_cases h : j = k
      · subst h; simp
      · have h' : (k == j) = false := beq_eq_false_iff_ne.mpr (fun e => h e.symm)
        simp only [h, ite_false, List.any_cons, h', Bool.false_or]

theorem getAttr_none_of_not_mem {j : String} :
    ∀ (l : List (String × String)), (∀ p ∈ l, p.1 ≠ j) → getAttr j l = none
  | [], _ => rfl
  | (a, b) :: l, h => by
    simp only [getAttr, h (a, b) List.mem_cons_self, ite_false]
    exact getAttr_none_of_not_mem l (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem getAttr_some_mem {j : String} {w : String} :
    ∀ (l : List (String × String)), getAttr j l = some w → (j, w) ∈ l
  | [], h => by cases h
  | (a, b) :: l, h => by
    simp only [getAttr] at h
    split at h
    · rename_i ha; cases h; subst ha; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (getAttr_some_mem l h)

theorem getAttr_of_mem_nodup {j w : String} :
    ∀ (l : List (String × String)), (l.map (·.1)).Nodup → (j, w) ∈ l → getAttr j l = some w
  | [], _, h => by cases h
  | (a, b) :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [getAttr]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have : a ≠ j := fun e => hn.1 ⟨(j, w), h, e.symm⟩
      simp only [this, ite_false]
      exact getAttr_of_mem_nodup l hn.2 h

/-- **An attribute update as a program** (attr.runtime.update, renderer.attr.nullish;
    sec-annex-d-elements-rint): on the reference store, when element `x` shows the attributes
    `old`, the program `attrPatch x old new` runs to its continuation with `x` showing exactly
    the attributes `new` (names that occur once in `new`). `attrPatch_update` instantiates `old`
    and `new` with the attributes of an element before and after `SvelteRender.update`. -/
theorem attrPatch_ref {E : Type} (x : Nat) (old new : List (String × String)) (next : XProg String E)
    (B : XRef String) (len : Nat) (τ : List (Out String E)) (r : Rec Nat String) (name : String)
    (as : List (String × String)) (hx : B.1 x = some r) (hk : r.kind = .element name as)
    (hold : ∀ j, getAttr j as = getAttr j old) (hnew : (new.map (·.1)).Nodup) :
    ∃ as', execRefX (attrPatch x old new next) B len τ =
        execRefX next (B.1.upd x (fun r => { r with kind := .element name as' }), B.2) len τ ∧
      ∀ j, getAttr j as' = getAttr j new := by
  simp only [attrPatch]
  obtain ⟨as1, h1, h2⟩ := setAttrs_ref x new _ B len τ r name as hx hk
  have hx1 : (B.1.upd x (fun r => { r with kind := .element name as1 })) x =
      some { r with kind := .element name as1 } := by simp [Store.upd, hx]
  obtain ⟨as2, h3, h4⟩ := remsRef x (old.filter (fun p => (getAttr p.1 new).isNone)) next
    (B.1.upd x (fun r => { r with kind := .element name as1 }), B.2) len τ _ name as1 hx1 rfl
  refine ⟨as2, ?_, ?_⟩
  · rw [h1, h3]
    congr 2
    funext m
    simp only [Store.upd]
    split
    · rename_i hm; subst hm; simp [hx]
    · rfl
  · intro j
    have hrev : getAttr j new.reverse = getAttr j new := by
      cases hn : getAttr j new with
      | some w =>
        have hnd : (new.reverse.map (·.1)).Nodup := by
          rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr hnew
        exact getAttr_of_mem_nodup _ hnd (List.mem_reverse.mpr (getAttr_some_mem new hn))
      | none =>
        apply getAttr_none_of_not_mem
        rintro ⟨a, b⟩ hp e
        simp only at e
        subst e
        have := getAttr_of_mem_nodup new hnew (List.mem_reverse.mp hp)
        rw [hn] at this; cases this
    rw [h4 j, h2 j, hold j, hrev]
    cases hn : getAttr j new with
    | some w =>
      have hrem : (old.filter (fun p => (getAttr p.1 new).isNone)).any (fun p => p.1 == j) = false := by
        simp only [List.any_eq_false, List.mem_filter, beq_iff_eq, Option.isNone_iff_eq_none]
        rintro p ⟨-, hp⟩ rfl
        rw [hn] at hp; cases hp
      simp [hrem]
    | none =>
      cases ho : getAttr j old with
      | none => simp
      | some w =>
        have : (old.filter (fun p => (getAttr p.1 new).isNone)).any (fun p => p.1 == j) = true := by
          simp only [List.any_eq_true, List.mem_filter, beq_iff_eq, Option.isNone_iff_eq_none]
          exact ⟨(j, w), ⟨getAttr_some_mem old ho, hn⟩, rfl⟩
        simp [this]

theorem foldr_rem_calls {E : Type} (x : Nat) :
    ∀ (rems : List (String × String)) (next : XProg String E),
      listenerCalls (rems.foldr (fun p acc => .removeAttribute x p.1 acc) next) = listenerCalls next
  | [], _ => rfl
  | _ :: rems, next => by simp only [List.foldr, listenerCalls, foldr_rem_calls x rems next]

/-- **An attribute update makes no listener call** (renderer.event.listener,
    sec-annex-d-elements-rint): the update program of the attributes of an element adds and
    removes no listener. -/
theorem attrPatch_calls {E : Type} (x : Nat) (old new : List (String × String)) (next : XProg String E) :
    listenerCalls (attrPatch x old new next) = listenerCalls next := by
  simp only [attrPatch, attrsProg_calls, foldr_rem_calls]

/-! ## Attribute updates derived from `SvelteRender.update` -/

section update
open SvelteRender
variable {V : Type}

theorem nodup_filter_append (l : List (String × String)) (k s : String) (h : (l.map (·.1)).Nodup) :
    (((l.filter (fun p => p.1 != k)) ++ [(k, s)]).map (·.1)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨(List.filter_sublist.map _).nodup h, by simp, ?_⟩
  intro a ha b hb
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  subst hb
  simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at ha
  obtain ⟨p, ⟨-, hp⟩, rfl⟩ := ha
  exact hp

/-- One attribute item keeps the attribute names distinct (sec-applyattribute: an attribute
    replaces an earlier one of the same name). -/
theorem attrStep_nodup (C : RCtx V) (spread : Bool) (sc : Scope V) (acc acc' : AttrAcc V) (a : RAttr)
    (hn : (acc.attrs.map (·.1)).Nodup) (h : attrStep C spread sc acc a = .ok acc') :
    (acc'.attrs.map (·.1)).Nodup := by
  cases a <;> simp only [attrStep] at h
  iterate 6 all_goals (try (first | (obtain ⟨_, -, h⟩ := E.bind_ok h) | (split at h)))
  all_goals (cases E.pure_ok h)
  all_goals first
    | exact hn
    | exact nodup_filter_append _ _ _ hn
    | exact (List.filter_sublist.map _).nodup hn

theorem foldlM_attrStep_nodup (C : RCtx V) (spread : Bool) (sc : Scope V) :
    ∀ (as : List RAttr) (acc acc' : AttrAcc V), (acc.attrs.map (·.1)).Nodup →
      as.foldlM (attrStep C spread sc) acc = .ok acc' → (acc'.attrs.map (·.1)).Nodup
  | [], acc, acc', hn, h => by
    simp only [List.foldlM_nil] at h
    cases E.pure_ok h; exact hn
  | a :: as, acc, acc', hn, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h2⟩ := E.bind_ok h
    exact foldlM_attrStep_nodup C spread sc as acc1 acc' (attrStep_nodup C spread sc acc acc1 a hn h1) h2

/-- **The attributes of the client model have distinct names** (sec-applyattribute,
    sec-annex-d-elements-rint): an invariant of the state that `attrsOf` computes. -/
theorem attrsOf_nodup (C : RCtx V) (spread : Bool) (sc : Scope V) (as : List RAttr) (d : EData V)
    (h : attrsOf C spread sc as = .ok d) : (d.attrs.map (·.1)).Nodup := by
  simp only [attrsOf] at h
  obtain ⟨acc, h1, h2⟩ := E.bind_ok h
  cases E.pure_ok h2
  exact foldlM_attrStep_nodup C spread sc as {} acc (by simp) h1

/-- **The update of a regular element** (attr.runtime.update, sec-annex-d-render-semantics):
    `SvelteRender.update` keeps the element (its identity) and gives it the state that `attrsOf`
    computes in the new scope. -/
theorem uNode_element (C : RCtx V) (P : SvelteRender.Prog) (g : Nat)
    (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (ns : Ns) (tag : String) (as : List RAttr) (cs : List RNode)
    (id : NodeId) (ns0 : Ns) (tag0 : String) (d : EData V) (kids : List (Inst V)) (y : Inst V)
    (h : uNode P C g callM callU p sc (.element ns tag as cs) (.elem id ns0 tag0 d kids) = .ok y) :
    ∃ d' kids', attrsOf C false sc as = .ok d' ∧ y = .elem id ns tag d' kids' := by
  unfold uNode at h
  obtain ⟨d', hd', h⟩ := E.bind_ok h
  obtain ⟨s, -, h⟩ := E.bind_ok h
  obtain ⟨kids', -, h⟩ := E.bind_ok h
  cases E.pure_ok h
  exact ⟨d', kids', hd', rfl⟩

/-- **The update of `svelte:element` with the same tag** (svelte-element.tag-same,
    attr.runtime.update, sec-annex-d-render-semantics): when the tag is still `t`, the update
    keeps the element and gives it the state that `attrsOf` computes with the rules of an
    element with a spread. -/
theorem uNode_dynamic_same (C : RCtx V) (P : SvelteRender.Prog) (g : Nat)
    (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (ns : Ns) (te : SvelteCore.Js) (as : List RAttr) (cs : List RNode)
    (t : String) (v : V) (hv : C.eval sc te = .ok v) (ht : C.truthy v = true) (hs : C.string? v = some t)
    (id : NodeId) (ns0 : Ns) (tag0 : String) (d : EData V) (kids : List (Inst V)) (y : Inst V)
    (h : uNode P C g callM callU p sc (.dynamic ns te as cs) (.dyn (some t) [.elem id ns0 tag0 d kids]) = .ok y) :
    ∃ d' kids', attrsOf C true sc as = .ok d' ∧
      y = .dyn (some t) [.elem id (creationNs ns t) (normTag (creationNs ns t) t) d' kids'] := by
  unfold uNode at h
  simp only at h
  rw [bindOkEq hv] at h
  simp only [ht, ite_true, hs] at h
  obtain ⟨d', hd', h⟩ := E.bind_ok h
  obtain ⟨s, -, h⟩ := E.bind_ok h
  obtain ⟨kids', -, h⟩ := E.bind_ok h
  cases E.pure_ok h
  exact ⟨d', kids', hd', rfl⟩
where
  bindOkEq {ε α β : Type} {x : Except ε α} {a : α} (hx : x = .ok a) (f : α → Except ε β) :
      (x >>= f) = f a := by subst hx; rfl

/-- **The attribute update program derived from `SvelteRender.update`** (attr.runtime.update,
    renderer.attr.nullish, attr.runtime.nullish-removed; sec-annex-d-elements-rint): let a
    regular element be updated by `SvelteRender.update` from its instance with state `d`, and let
    the store node `x` show the attributes `d.attrs` of that instance. The update keeps the
    element, with the state `d'` computed in the new scope, and the program
    `attrPatch x d.attrs d'.attrs` leaves `x` showing exactly the attributes `d'.attrs`. -/
theorem attrPatch_update {E : Type} (C : RCtx V) (P : SvelteRender.Prog) (g : Nat)
    (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (ns : Ns) (tag : String) (as : List RAttr) (cs : List RNode)
    (id : NodeId) (ns0 : Ns) (tag0 : String) (d : EData V) (kids : List (Inst V)) (y : Inst V)
    (h : uNode P C g callM callU p sc (.element ns tag as cs) (.elem id ns0 tag0 d kids) = .ok y)
    (x : Nat) (next : XProg String E) (B : XRef String) (len : Nat) (τ : List (Out String E))
    (r : Rec Nat String) (name : String) (as0 : List (String × String))
    (hx : B.1 x = some r) (hk : r.kind = .element name as0) (hold : ∀ j, getAttr j as0 = getAttr j d.attrs) :
    ∃ d' kids', y = .elem id ns tag d' kids' ∧ attrsOf C false sc as = .ok d' ∧
      ∃ as', execRefX (attrPatch x d.attrs d'.attrs next) B len τ =
          execRefX next (B.1.upd x (fun r => { r with kind := .element name as' }), B.2) len τ ∧
        ∀ j, getAttr j as' = getAttr j d'.attrs := by
  obtain ⟨d', kids', hd', rfl⟩ := uNode_element C P g callM callU p sc ns tag as cs id ns0 tag0 d kids y h
  exact ⟨d', kids', rfl, hd', attrPatch_ref x d.attrs d'.attrs next B len τ r name as0 hx hk hold
    (attrsOf_nodup C false sc as d' hd')⟩

/-- **The attribute update program of `svelte:element`** (svelte-element.tag-same,
    attr.runtime.update, renderer.attr.nullish; sec-annex-d-elements-rint): as
    `attrPatch_update`, for a `svelte:element` whose tag stays `t`. -/
theorem attrPatch_update_dyn {E : Type} (C : RCtx V) (P : SvelteRender.Prog) (g : Nat)
    (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (ns : Ns) (te : SvelteCore.Js) (as : List RAttr) (cs : List RNode)
    (t : String) (v : V) (hv : C.eval sc te = .ok v) (ht : C.truthy v = true) (hs : C.string? v = some t)
    (id : NodeId) (ns0 : Ns) (tag0 : String) (d : EData V) (kids : List (Inst V)) (y : Inst V)
    (h : uNode P C g callM callU p sc (.dynamic ns te as cs) (.dyn (some t) [.elem id ns0 tag0 d kids]) = .ok y)
    (x : Nat) (next : XProg String E) (B : XRef String) (len : Nat) (τ : List (Out String E))
    (r : Rec Nat String) (name : String) (as0 : List (String × String))
    (hx : B.1 x = some r) (hk : r.kind = .element name as0) (hold : ∀ j, getAttr j as0 = getAttr j d.attrs) :
    ∃ d' kids', y = .dyn (some t) [.elem id (creationNs ns t) (normTag (creationNs ns t) t) d' kids'] ∧
      attrsOf C true sc as = .ok d' ∧
      ∃ as', execRefX (attrPatch x d.attrs d'.attrs next) B len τ =
          execRefX next (B.1.upd x (fun r => { r with kind := .element name as' }), B.2) len τ ∧
        ∀ j, getAttr j as' = getAttr j d'.attrs := by
  obtain ⟨d', kids', hd', rfl⟩ :=
    uNode_dynamic_same C P g callM callU p sc ns te as cs t v hv ht hs id ns0 tag0 d kids y h
  exact ⟨d', kids', rfl, hd', attrPatch_ref x d.attrs d'.attrs next B len τ r name as0 hx hk hold
    (attrsOf_nodup C true sc as d' hd')⟩

end update

end SvelteElements.Ext
