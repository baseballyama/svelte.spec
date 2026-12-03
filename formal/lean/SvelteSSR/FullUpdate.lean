/-
  Annex D.7 (SvelteSSR): updates of the hydrated DOM (sec-annex-d-ssr-full-update).

  `hydrate_update` (`SvelteSSR/Theorems.lean`) is about the instance of a hydration: its updates
  have the view of `render`. After a repair that keeps a server value, the hydrated DOM is not
  the view of the instance: an `{@html}` tag keeps the server's nodes (hydrate.html.kept) and
  `src`, `srcset` and the `href` of `link` keep their server value (attr.runtime.hydration-src).
  This file models what an update does to such a DOM, through the identities of the nodes of
  SvelteRender (`NodeId`): an update keeps a DOM node while the instance keeps its identity, and
  applies to it only the values that changed.

  * `patchAttrs`: the attributes of a kept element after an update (attr.runtime.update): an
    attribute whose client value changed gets the new value or is removed; any other attribute
    keeps its DOM value, which after hydration may be the server's.
  * `uNode_html_keep`, `uNode_html_replace`: SvelteRender keeps the identity of the nodes of an
    `{@html}` tag exactly when the new value is strictly equal to the previous one
    (html-tag.update).
  * `realizeL`: the DOM of an instance after an update, given the DOM state that the hydration
    left (`HState`): kept `{@html}` nodes are reused by identity, kept elements have their
    attributes patched against the client attributes at hydration, everything else is the
    client's DOM. It is the DOM after the first update; the state after an update is not computed.
  * `realize_clean`: without kept server state the DOM after an update is the client's DOM of
    the new instance, so, by `update_view`, the DOM of `render` (api.hydrate.interactive).
  * `html_update_replaces` (hydrate.html.update): after hydration kept the server's nodes of an
    `{@html}` tag, an update whose value is not strictly equal to the previous one replaces them
    with the client's content.
  * `repairAttrs_lookup`, `hydrated_attr_value` (hydrate.attribute.repair,
    attr.runtime.hydration-src, attr.runtime.update): the value of an attribute after hydration,
    and after hydration and an update: the client value, except an attribute of
    `keepsServerValue` whose client value has not changed since hydration, which keeps its server
    value.
  * `stOf`, `realize_stOf`, `hydrate_state`, `ssr_hydrate_state`: the state is built from the
    hydrated nodes, and `realize` of it is the DOM that `hydrate` leaves; `hydrated_update_attr`
    applies `hydrated_attr_value` to an element of that state that an update keeps.
-/
import SvelteSSR.FullAttrs

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Attributes of a kept element -/

/-- The value of the attribute named `k`, the first of that name (getAttribute,
    [DOM, get an attribute by name](https://dom.spec.whatwg.org/#concept-element-attributes-get-by-name))
    (sec-annex-d-ssr-full-update). -/
def attrLookup (k : Str) : List (Str × Str) → Option Str
  | [] => none
  | (k', v) :: rest => if k' = k then some v else attrLookup k rest

/-- Sets or removes the attribute `k` of a DOM element (attr.runtime.update,
    attr.runtime.nullish-removed): `some v` sets it (`setAttrIn`), `none` removes every attribute
    of that name (sec-annex-d-ssr-full-update). -/
def putAttr (dom : List (Str × Str)) (k : Str) : Option Str → List (Str × Str)
  | some v => setAttrIn dom k v
  | none => dom.filter (fun a => !(a.1 = k))

/-- The attributes of a kept element after an update (attr.runtime.update,
    sec-annex-d-ssr-full-update): `dom` is its DOM attributes before the update, `old` and `new`
    the attributes that the client renders before and after it. Each attribute whose client value
    changed is set to the new value or removed; the others keep their DOM value. -/
def patchAttrs (dom old new : List (Str × Str)) : List (Str × Str) :=
  ((old ++ new).map Prod.fst).foldl
    (fun acc k => if attrLookup k new = attrLookup k old then acc else putAttr acc k (attrLookup k new))
    dom

theorem attrLookup_map_set (k v k' : Str) : ∀ (dom : List (Str × Str)),
    attrLookup k' (dom.map (fun a => if a.1 = k then (k, v) else a)) =
      if k = k' then (if dom.any (fun a => a.1 == k) then some v else none) else attrLookup k' dom
  | [] => by by_cases h : k = k' <;> simp [attrLookup, h]
  | (a1, a2) :: rest => by
    have ih := attrLookup_map_set k v k' rest
    by_cases h1 : a1 = k
    · subst h1
      by_cases h2 : a1 = k'
      · subst h2; simp [attrLookup]
      · simp [attrLookup, h2, ih]
    · by_cases h2 : a1 = k'
      · subst h2
        have : k ≠ a1 := fun e => h1 e.symm
        simp [attrLookup, h1, this]
      · have e : ((a1, a2) :: rest).any (fun a => a.1 == k) = rest.any (fun a => a.1 == k) := by
          have : (a1 == k) = false := by simpa using h1
          simp only [List.any_cons, this, Bool.false_or]
        simp only [List.map_cons, h1, ite_false, attrLookup, h2, ih, e]

theorem attrLookup_append_one (k v k' : Str) : ∀ (dom : List (Str × Str)),
    dom.any (fun a => a.1 == k) = false →
    attrLookup k' (dom ++ [(k, v)]) = if k = k' then some v else attrLookup k' dom
  | [], _ => by by_cases h : k = k' <;> simp [attrLookup, h]
  | (a1, a2) :: rest, hany => by
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hany
    have ih := attrLookup_append_one k v k' rest hany.2
    by_cases h2 : a1 = k'
    · subst h2
      have : k ≠ a1 := fun e => hany.1 e.symm
      simp [attrLookup, this]
    · simp [attrLookup, h2, ih]

theorem attrLookup_setAttrIn (dom : List (Str × Str)) (k v k' : Str) :
    attrLookup k' (setAttrIn dom k v) = if k = k' then some v else attrLookup k' dom := by
  unfold setAttrIn
  split
  · rename_i hany
    rw [attrLookup_map_set]
    simp [hany]
  · rename_i hany
    exact attrLookup_append_one k v k' dom ((Bool.not_eq_true _).mp hany)

theorem attrLookup_filter (dom : List (Str × Str)) (k k' : Str) :
    attrLookup k' (dom.filter (fun a => !(a.1 = k))) = if k = k' then none else attrLookup k' dom := by
  induction dom with
  | nil => simp [attrLookup]
  | cons a rest ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases h1 : a1 = k
    · subst h1
      simp only [List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ih,
        attrLookup]
      by_cases h : a1 = k' <;> simp [h]
    · simp only [List.filter_cons, h1, decide_false, Bool.not_false, ite_true, attrLookup, ih]
      by_cases h2 : a1 = k'
      · subst h2
        have : k ≠ a1 := fun e => h1 e.symm
        simp [this]
      · simp [h2]

theorem attrLookup_putAttr (dom : List (Str × Str)) (k k' : Str) (o : Option Str) :
    attrLookup k' (putAttr dom k o) = if k = k' then o else attrLookup k' dom := by
  cases o with
  | none => simp [putAttr, attrLookup_filter]
  | some v => simp [putAttr, attrLookup_setAttrIn]

theorem foldl_patch (old new : List (Str × Str)) (k : Str) :
    ∀ (names : List Str) (dom : List (Str × Str)),
      attrLookup k (names.foldl
        (fun acc k => if attrLookup k new = attrLookup k old then acc
          else putAttr acc k (attrLookup k new)) dom) =
      if k ∈ names ∧ attrLookup k new ≠ attrLookup k old then attrLookup k new else attrLookup k dom
  | [], dom => by simp
  | n :: names, dom => by
    simp only [List.foldl_cons]
    rw [foldl_patch old new k names]
    by_cases hc : attrLookup n new = attrLookup n old
    · simp only [hc, ite_true]
      by_cases hk : k = n
      · subst hk; simp [hc]
      · simp [hk]
    · simp only [hc, ite_false, attrLookup_putAttr]
      by_cases hk : k = n
      · subst hk; simp [hc]
      · have : n ≠ k := fun e => hk e.symm
        simp [hk, this]

theorem attrLookup_mem_names {k : Str} : ∀ {as : List (Str × Str)} {v : Str},
    attrLookup k as = some v → k ∈ as.map Prod.fst
  | [], _, h => by simp [attrLookup] at h
  | (k', w) :: rest, v, h => by
    simp only [attrLookup] at h
    split at h
    · rename_i e; subst e; simp
    · exact List.mem_cons_of_mem _ (attrLookup_mem_names h)

/-- **Changed attributes** (attr.runtime.update): after an update, an attribute whose client value
    changed has the new client value, or is absent when the client no longer renders it. -/
theorem patchAttrs_changed (dom old new : List (Str × Str)) (k : Str)
    (h : attrLookup k new ≠ attrLookup k old) :
    attrLookup k (patchAttrs dom old new) = attrLookup k new := by
  unfold patchAttrs
  rw [foldl_patch]
  have hk : k ∈ (old ++ new).map Prod.fst := by
    cases hn : attrLookup k new with
    | some v => simp only [List.map_append, List.mem_append]; exact Or.inr (attrLookup_mem_names hn)
    | none =>
      cases ho : attrLookup k old with
      | none => rw [hn, ho] at h; exact absurd rfl h
      | some v =>
        simp only [List.map_append, List.mem_append]; exact Or.inl (attrLookup_mem_names ho)
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, h⟩)]

/-- **Unchanged attributes** (attr.runtime.update; Annex E for setting an equal value again):
    after an update, an attribute whose client value did not change keeps its DOM value. -/
theorem patchAttrs_same (dom old new : List (Str × Str)) (k : Str)
    (h : attrLookup k new = attrLookup k old) :
    attrLookup k (patchAttrs dom old new) = attrLookup k dom := by
  unfold patchAttrs
  rw [foldl_patch]
  simp [h]

/-! ## `{@html}` and the identities of SvelteRender -/

section html
variable (P : Prog) (C : RCtx V) (g : Nat)
  (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))

/-- **SvelteRender keeps the nodes of an unchanged `{@html}` tag** (html-tag.update): an update
    whose new value is strictly equal to the previous one keeps the identity of the nodes. -/
theorem uNode_html_keep (p : List Nat) (sc : Scope V) (e : Js) (id : NodeId) (v0 : V) (s0 : String)
    (x : Inst V) (h : uNode P C g callM callU p sc (.html e) (.raw id v0 s0) = .ok x) :
    ∃ v s, x = .raw (if C.strictEq v0 v then id else (g, p)) v s := by
  simp only [uNode] at h
  obtain ⟨v, -, h⟩ := E.bind_ok h
  obtain ⟨s, -, h⟩ := E.bind_ok h
  refine ⟨v, s, ?_⟩
  by_cases hq : C.strictEq v0 v = true
  · simp only [hq, ite_true] at h ⊢; exact (E.pure_ok h).symm
  · simp only [hq, Bool.false_eq_true, ite_false] at h ⊢; exact (E.pure_ok h).symm

/-- **SvelteRender replaces the nodes of a changed `{@html}` tag** (html-tag.update): an update
    whose new value is not strictly equal to the previous one gives the nodes a new identity, of
    the generation of the update. -/
theorem uNode_html_replace (p : List Nat) (sc : Scope V) (e : Js) (id : NodeId) (v0 : V)
    (s0 : String) (x : Inst V) (h : uNode P C g callM callU p sc (.html e) (.raw id v0 s0) = .ok x) :
    ∀ id' v s, x = .raw id' v s → C.strictEq v0 v = false → id' = (g, p) := by
  intro id' v s hx hq
  obtain ⟨v1, s1, hx1⟩ := uNode_html_keep P C g callM callU p sc e id v0 s0 x h
  rw [hx] at hx1
  simp only [Inst.raw.injEq] at hx1
  obtain ⟨h1, h2, -⟩ := hx1
  subst h2
  simp [hq] at h1
  exact h1

end html

/-! ## The DOM after an update -/

/-- What the DOM keeps from the previous state of a hydrated instance (sec-annex-d-ssr-full-update):
    the nodes of each `{@html}` tag, by identity (after hydration, the server's nodes,
    hydrate.html.kept), and, for each element, by identity, its DOM attributes and the attributes
    that the client rendered (after hydration, the repaired server attributes and the client's,
    hydrate.attribute.repair). -/
structure HState (V : Type) where
  raws : List (NodeId × List (DNode (Lis V)))
  attrs : List (NodeId × (List (Str × Str) × List (Str × Str)))

/-- The empty state: nothing kept (sec-annex-d-ssr-full-update). -/
def HState.clean : HState V := ⟨[], []⟩

/-- The entry of an identity (sec-annex-d-ssr-full-update). -/
def idLookup {β : Type} (id : NodeId) : List (NodeId × β) → Option β
  | [] => none
  | (i, b) :: rest => if i = id then some b else idLookup id rest

mutual
/-- The DOM of an instance after an update, without markers and special elements
    (sec-annex-d-ssr-full-update): a text has its new data (markup.expression-tag.update); an
    `{@html}` tag whose nodes were kept by identity keeps the DOM nodes it had (html-tag.update),
    otherwise it has the client's markup; an element has the client's listeners and children, and
    its attributes are patched (`patchAttrs`) when its identity was kept, and are the client's
    otherwise; a block has the DOM of its content. -/
def realize (st : HState V) : Inst V → List (DNode (Lis V))
  | .text _ s => [.text s.toList]
  | .raw id _ s =>
    match idLookup id st.raws with
    | some c => c
    | none => if s = "" then [] else [.raw s.toList]
  | .elem id ns tag d cs =>
    if isSpecialTag tag then []
    else
      [.element ns tag.toList
        (match idLookup id st.attrs with
         | some (dom, old) => patchAttrs dom old (dAttrs d)
         | none => dAttrs d) d.listeners (realizeL st cs)]
  | .none => []
  | .ifb _ c => realizeL st c
  | .each items _ fb => realizeL st items ++ realizeL st fb
  | .item _ c => realizeL st c
  | .key _ c => realizeL st c
  | .await _ c => realizeL st c
  | .call _ c => realizeL st c
  | .comp c => realizeL st c
  | .dyn _ c => realizeL st c
  | .boundary _ c => realizeL st c

/-- `realize` of a list of instances, in order (sec-annex-d-ssr-full-update). -/
def realizeL (st : HState V) : List (Inst V) → List (DNode (Lis V))
  | [] => []
  | x :: xs => realize st x ++ realizeL st xs
end

mutual
theorem realize_clean : ∀ (x : Inst V), realize HState.clean x = dStripL (domOfL (Inst.view x))
  | .text _ s => by simp [realize, Inst.view, domOfL, domOf, dStripL, dStrip]
  | .raw _ _ s => by
    by_cases h : s = "" <;> simp [realize, idLookup, HState.clean, Inst.view, domOfL, domOf, h,
      dStripL, dStrip]
  | .elem _ ns tag d cs => by
    by_cases h : isSpecialTag tag = true
    · simp [realize, h, Inst.view, domOfL, domOf, dStripL, dStrip, dSpecial_toList]
    · have := realizeL_clean cs
      simp only [HState.clean] at this
      simp [realize, h, Inst.view, domOfL, domOf, dStripL, dStrip, dSpecial_toList, idLookup,
        HState.clean, this]
  | .none => rfl
  | .ifb _ c => by simp [realize, Inst.view, realizeL_clean c]
  | .each items _ fb => by
    simp [realize, Inst.view, realizeL_clean items, realizeL_clean fb, domOfL_append, dStripL_append]
  | .item _ c => by simp [realize, Inst.view, realizeL_clean c]
  | .key _ c => by simp [realize, Inst.view, realizeL_clean c]
  | .await _ c => by simp [realize, Inst.view, realizeL_clean c]
  | .call _ c => by simp [realize, Inst.view, realizeL_clean c]
  | .comp c => by simp [realize, Inst.view, realizeL_clean c]
  | .dyn _ c => by simp [realize, Inst.view, realizeL_clean c]
  | .boundary _ c => by simp [realize, Inst.view, realizeL_clean c]

theorem realizeL_clean : ∀ (xs : List (Inst V)),
    realizeL HState.clean xs = dStripL (domOfL (Inst.viewL xs))
  | [] => rfl
  | x :: xs => by
    simp [realizeL, realize_clean x, realizeL_clean xs, Inst.viewL, domOfL_append, dStripL_append]
end

/-- **Updates of a DOM without kept server state** (api.hydrate.interactive,
    sec-annex-d-ssr-full-update): when the hydration or the previous update left nothing of the
    server (`HState.clean`, as `hydrate_ssr` does for the model's own output in the same scope),
    the DOM after any update of a healthy instance is the client's DOM of `render` for the new
    scope, without its special elements. -/
theorem update_realize_clean (P : Prog) (C : RCtx V) (g' fuel : Nat) (sc' : Scope V)
    (ns : List RNode) (is is' : List (Inst V)) (hw : WFs P ns is)
    (hh : Inst.healthyL is = true) (hu : update P C g' fuel [] sc' ns is = .ok is') :
    ∃ ts, render P C fuel sc' ns = .ok ts ∧ realizeL HState.clean is' = domOfL (Tree.stripL ts) := by
  have hv := update_view P C g' fuel [] sc' ns is hw hh
  rw [hu] at hv
  cases hr : render P C fuel sc' ns with
  | error e => rw [hr] at hv; cases hv
  | ok ts =>
    rw [hr] at hv
    simp only [Except.map, Except.ok.injEq] at hv
    exact ⟨ts, rfl, by rw [realizeL_clean, ← hv, strip_domL]⟩

/-- **A changed `{@html}` value replaces the server's nodes** (hydrate.html.update,
    sec-annex-d-ssr-full-update): after hydration kept the server's nodes of an `{@html}` tag
    (any `kept` nodes under its identity), an update of SvelteRender whose value is not strictly
    equal to the previous one, in a generation that no kept identity has, leaves the client's
    markup in the DOM, as on the client. -/
theorem html_update_replaces (P : Prog) (C : RCtx V) (g : Nat)
    (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (e : Js) (id : NodeId) (v0 : V) (s0 : String) (st : HState V)
    (hg : ∀ q b, (q, b) ∈ st.raws → q.1 ≠ g) (x : Inst V)
    (h : uNode P C g callM callU p sc (.html e) (.raw id v0 s0) = .ok x) :
    ∀ id' v s, x = .raw id' v s → C.strictEq v0 v = false →
      realize st x = if s = "" then [] else [.raw s.toList] := by
  intro id' v s hx hq
  have hid := uNode_html_replace P C g callM callU p sc e id v0 s0 x h id' v s hx hq
  subst hx hid
  have hn : idLookup (g, p) st.raws = none := by
    generalize st.raws = l at hg
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨q, b⟩ := a
      have hq : q ≠ (g, p) := fun e => hg q b (List.mem_cons_self ..) (by rw [e])
      simp only [idLookup, hq, ite_false]
      exact ih (fun q' b' hm => hg q' b' (List.mem_cons_of_mem _ hm))
  simp [realize, hn]

/-- **An unchanged `{@html}` value keeps the server's nodes** (html-tag.update, hydrate.html.kept;
    sec-annex-d-ssr-full-update): an update whose value is strictly equal to the previous one
    keeps the nodes that the DOM had, also the server's nodes that hydration kept. -/
theorem html_update_keeps (P : Prog) (C : RCtx V) (g : Nat)
    (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (e : Js) (id : NodeId) (v0 : V) (s0 : String) (st : HState V)
    (kept : List (DNode (Lis V))) (hk : idLookup id st.raws = some kept) (x : Inst V)
    (h : uNode P C g callM callU p sc (.html e) (.raw id v0 s0) = .ok x) :
    ∀ id' v s, x = .raw id' v s → C.strictEq v0 v = true → realize st x = kept := by
  intro id' v s hx hq
  obtain ⟨v1, s1, hx1⟩ := uNode_html_keep P C g callM callU p sc e id v0 s0 x h
  rw [hx] at hx1
  simp only [Inst.raw.injEq] at hx1
  obtain ⟨h1, h2, -⟩ := hx1
  subst h2
  simp only [hq, ite_true] at h1
  subst h1 hx
  simp [realize, hk]

/-! ## The value of an attribute after hydration and an update -/

theorem attrLookup_of_mem {k v : Str} : ∀ {as : List (Str × Str)}, (as.map Prod.fst).Nodup →
    (k, v) ∈ as → attrLookup k as = some v
  | [], _, h => by cases h
  | (k', w) :: rest, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [attrLookup]
    rcases List.mem_cons.mp h with e | h
    · cases e; simp
    · have : k' ≠ k := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨(k, v), h, rfl⟩)
      simp only [this, ite_false]
      exact attrLookup_of_mem hn.2 h

theorem attrLookup_none_of_not_mem {k : Str} : ∀ {as : List (Str × Str)}, k ∉ as.map Prod.fst →
    attrLookup k as = none
  | [], _ => rfl
  | (k', w) :: rest, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hk : ¬k' = k := fun e => h.1 e.symm
    simp only [attrLookup, hk, ite_false]
    exact attrLookup_none_of_not_mem h.2

theorem setAttrIn_names (as : List (Str × Str)) (k v : Str) (hn : (as.map Prod.fst).Nodup) :
    ((setAttrIn as k v).map Prod.fst).Nodup := by
  unfold setAttrIn
  split
  · rw [List.map_map]
    have : (Prod.fst ∘ fun a : Str × Str => if a.1 = k then (k, v) else a) = Prod.fst := by
      funext a; by_cases h : a.1 = k <;> simp [h]
    rw [this]; exact hn
  · rename_i hany
    rw [List.map_append, List.nodup_append]
    refine ⟨hn, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb e
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hany
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact hany p hp rfl

/-- The value of an attribute after `setAll` (hydrate.attribute.repair, sec-annex-d-ssr-full-update):
    the server value for an attribute of `keepsServerValue`, otherwise the client value, or the
    server value when the client does not render the attribute. -/
theorem setAll_lookup (el k : Str) : ∀ (cl sv : List (Str × Str)), (sv.map Prod.fst).Nodup →
    (cl.map Prod.fst).Nodup →
    attrLookup k (setAll el sv cl).1 =
      if keepsServerValue el k = true then attrLookup k sv else (attrLookup k cl).or (attrLookup k sv)
  | [], sv, _, _ => by by_cases h : keepsServerValue el k = true <;> simp [setAll, attrLookup, h]
  | (k', v) :: rest, sv, hs, hc => by
    simp only [List.map_cons, List.nodup_cons] at hc
    have hrest : k' ∉ rest.map Prod.fst := hc.1
    simp only [setAll]
    split
    · rename_i hskip
      rw [setAll_lookup el k rest sv hs hc.2]
      by_cases hk : k' = k
      · subst hk
        have hr : attrLookup k' rest = none := attrLookup_none_of_not_mem hrest
        simp only [attrLookup, ite_true, hr, Option.none_or, Option.some_or]
        by_cases hkeep : keepsServerValue el k' = true
        · simp [hkeep]
        · have hm : (k', v) ∈ sv := by simpa [hkeep] using hskip
          simp [hkeep, attrLookup_of_mem hs hm]
      · simp [attrLookup, hk]
    · rename_i hset
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hset
      rw [setAll_lookup el k rest _ (setAttrIn_names sv k' v hs) hc.2, attrLookup_setAttrIn]
      by_cases hk : k' = k
      · subst hk
        have hr : attrLookup k' rest = none := attrLookup_none_of_not_mem hrest
        simp [attrLookup, hset.1, hr]
      · simp [attrLookup, hk]

theorem attrLookup_filter_key (k : Str) (p : Str × Str → Bool) (q : Str → Bool)
    (hp : ∀ a, p a = q a.1) : ∀ (as : List (Str × Str)),
    attrLookup k (as.filter p) = if q k = true then attrLookup k as else none
  | [] => by by_cases h : q k = true <;> simp [attrLookup, h]
  | (k', w) :: rest => by
    have ih := attrLookup_filter_key k p q hp rest
    by_cases hk : k' = k
    · subst hk
      by_cases h : q k' = true
      · simp [hp, h, attrLookup]
      · simp [hp, h, ih]
    · by_cases h : q k' = true
      · simp [hp, h, attrLookup, hk, ih]
      · simp [hp, h, ih, attrLookup, hk]

/-- **The value of an attribute after hydration** (hydrate.attribute.repair,
    attr.runtime.hydration-src; sec-annex-d-ssr-full-update): when the server attributes `sv` and
    the client attributes `cl` of a claimed element have names that occur once, its attribute `k`
    after hydration has the server value when `k` is of `keepsServerValue`, and the client value
    otherwise (absent when the client does not render it). -/
theorem repairAttrs_lookup (el : Str) (sv cl : List (Str × Str)) (k : Str)
    (hs : (sv.map Prod.fst).Nodup) (hc : (cl.map Prod.fst).Nodup) :
    attrLookup k (repairAttrs el sv cl).1 =
      if keepsServerValue el k = true then attrLookup k sv else attrLookup k cl := by
  simp only [repairAttrs]
  rw [attrLookup_filter_key k (keepAttr el cl) (fun n => keepsServerValue el n || cl.any (fun c => c.1 == n))
    (fun a => rfl), setAll_lookup el k cl sv hs hc]
  by_cases hkeep : keepsServerValue el k = true
  · simp [hkeep]
  · simp only [hkeep, Bool.false_or, Bool.false_eq_true, ite_false]
    by_cases hany : cl.any (fun c => c.1 == k) = true
    · simp only [hany, ite_true]
      obtain ⟨⟨k', v⟩, hm, e⟩ := List.any_eq_true.mp hany
      simp only [beq_iff_eq] at e
      subst e
      simp [attrLookup_of_mem hc hm]
    · have : attrLookup k cl = none := by
        apply attrLookup_none_of_not_mem
        intro hm
        obtain ⟨⟨k', v⟩, hm', e⟩ := List.mem_map.mp hm
        exact hany (List.any_eq_true.mpr ⟨(k', v), hm', by simpa using e⟩)
      simp [hany, this]

/-- **Attributes after hydration and an update** (hydrate.attribute.repair,
    attr.runtime.hydration-src, attr.runtime.update; sec-annex-d-ssr-full-update): for an element
    that hydration claimed with server attributes `sv` while the client rendered `cl`, and that the
    first update after hydration keeps while the client now renders `cl'`, the attribute `k` of
    the DOM has the client value `attrLookup k cl'` (absent when the client does not render it),
    except when `k` is of `keepsServerValue` and its client value did not change: then it keeps
    the server value. Names occur once in `sv` and `cl`. -/
theorem hydrated_attr_value (el : Str) (sv cl cl' : List (Str × Str)) (k : Str)
    (hs : (sv.map Prod.fst).Nodup) (hc : (cl.map Prod.fst).Nodup) :
    attrLookup k (patchAttrs (repairAttrs el sv cl).1 cl cl') =
      if keepsServerValue el k = true ∧ attrLookup k cl' = attrLookup k cl then attrLookup k sv
      else attrLookup k cl' := by
  by_cases hch : attrLookup k cl' = attrLookup k cl
  · rw [patchAttrs_same _ _ _ k hch, repairAttrs_lookup el sv cl k hs hc]
    by_cases hkeep : keepsServerValue el k = true
    · simp [hkeep, hch]
    · simp [hkeep, hch]
  · rw [patchAttrs_changed _ _ _ k hch]
    simp [hch]

theorem attrLookup_some_mem {k v : Str} : ∀ {as : List (Str × Str)}, attrLookup k as = some v → (k, v) ∈ as
  | [], h => by simp [attrLookup] at h
  | (k', w) :: rest, h => by
    simp only [attrLookup] at h
    split at h
    · rename_i e; subst e; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (attrLookup_some_mem h)

theorem attrLookup_none {k : Str} : ∀ {as : List (Str × Str)}, attrLookup k as = none → ∀ v, (k, v) ∉ as
  | [], _, _, hm => by simp at hm
  | (k', w) :: rest, h, v, hm => by
    simp only [attrLookup] at h
    split at h
    · cases h
    · rename_i hk
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, -⟩ | hm
      · exact hk rfl
      · exact attrLookup_none h v hm

/-- **A changed `src` gets the client value** (attr.runtime.hydration-src, attr.runtime.update;
    sec-annex-d-ssr-full-update): the server value of an attribute of `keepsServerValue` that
    hydration kept is replaced once the client value changes. -/
theorem hydrated_src_changed (el : Str) (sv cl cl' : List (Str × Str)) (k v : Str)
    (h : attrLookup k cl' = some v) (hc : attrLookup k cl ≠ some v) :
    (k, v) ∈ patchAttrs (repairAttrs el sv cl).1 cl cl' := by
  have := patchAttrs_changed (repairAttrs el sv cl).1 cl cl' k (by rw [h]; exact fun e => hc e.symm)
  rw [h] at this
  exact attrLookup_some_mem this

/-! ## The state that hydration leaves -/

/-- The identities that a state has an entry for (sec-annex-d-ssr-full-update). -/
def HState.keys (st : HState V) : List NodeId := st.raws.map Prod.fst ++ st.attrs.map Prod.fst

/-- The entries of two states, the first one first (sec-annex-d-ssr-full-update). -/
def HState.append (a b : HState V) : HState V := ⟨a.raws ++ b.raws, a.attrs ++ b.attrs⟩

mutual
/-- The state that hydration leaves for an instance whose hydrated DOM nodes, without markers, are
    `D` (hydrate.html.kept, hydrate.attribute.repair; sec-annex-d-ssr-full-update): for an `{@html}`
    tag, its hydrated nodes (the server's, which hydration keeps); for an element, its hydrated
    attributes and the attributes that the client rendered. `D` is cut between the instances by
    the number of nodes of their client DOM. -/
def stOf : Inst V → List (DNode (Lis V)) → HState V
  | .text _ _, _ => HState.clean
  | .raw id _ _, D => ⟨[(id, D)], []⟩
  | .elem id _ tag d cs, D =>
    if isSpecialTag tag then HState.clean
    else match D with
      | [.element _ _ a _ kids] =>
        let st := stOfL cs kids
        ⟨st.raws, (id, (a, dAttrs d)) :: st.attrs⟩
      | _ => HState.clean
  | .none, _ => HState.clean
  | .ifb _ c, D => stOfL c D
  | .each items _ fb, D =>
    (stOfL items (D.take (realizeL HState.clean items).length)).append
      (stOfL fb (D.drop (realizeL HState.clean items).length))
  | .item _ c, D => stOfL c D
  | .key _ c, D => stOfL c D
  | .await _ c, D => stOfL c D
  | .call _ c, D => stOfL c D
  | .comp c, D => stOfL c D
  | .dyn _ c, D => stOfL c D
  | .boundary _ c, D => stOfL c D

/-- `stOf` of a list of instances (sec-annex-d-ssr-full-update). -/
def stOfL : List (Inst V) → List (DNode (Lis V)) → HState V
  | [], _ => HState.clean
  | x :: xs, D =>
    (stOf x (D.take (realize HState.clean x).length)).append
      (stOfL xs (D.drop (realize HState.clean x).length))
end

mutual
/-- The non-special elements of an instance whose DOM `realize` gives, with their identities,
    names and client attributes (sec-annex-d-ssr-full-update). -/
def Inst.elemAttrs : Inst V → List (NodeId × Str × List (Str × Str))
  | .elem id _ tag d cs => if isSpecialTag tag then [] else (id, tag.toList, dAttrs d) :: Inst.elemAttrsL cs
  | .ifb _ c => Inst.elemAttrsL c
  | .each items _ fb => Inst.elemAttrsL items ++ Inst.elemAttrsL fb
  | .item _ c => Inst.elemAttrsL c
  | .key _ c => Inst.elemAttrsL c
  | .await _ c => Inst.elemAttrsL c
  | .call _ c => Inst.elemAttrsL c
  | .comp c => Inst.elemAttrsL c
  | .dyn _ c => Inst.elemAttrsL c
  | .boundary _ c => Inst.elemAttrsL c
  | _ => []

/-- `elemAttrs` of a list of instances (sec-annex-d-ssr-full-update). -/
def Inst.elemAttrsL : List (Inst V) → List (NodeId × Str × List (Str × Str))
  | [] => []
  | x :: xs => Inst.elemAttrs x ++ Inst.elemAttrsL xs
end

/-- The elements of DOM nodes with their names and attributes, at any depth
    (sec-annex-d-ssr-full-update). -/
def elemsD {L : Type} : List (DNode L) → List (Str × List (Str × Str))
  | [] => []
  | .element _ n a _ cs :: xs => (n, a) :: (elemsD cs ++ elemsD xs)
  | _ :: xs => elemsD xs

/-- What hydration records for the elements (hydrate.attribute.repair, sec-annex-d-ssr-full-update):
    every attribute entry of `st` is a non-special element of the instances `xs`, with the client
    attributes it had when it was hydrated, and DOM attributes that `repairAttrs` gives from the
    attributes of an element of the same name in the target `Sv` before hydration. -/
def StOK (xs : List (Inst V)) (Sv : List (DNode (Lis V))) (st : HState V) : Prop :=
  ∀ e ∈ st.attrs, ∃ el s, (e.1, el, e.2.2) ∈ Inst.elemAttrsL xs ∧ (el, s) ∈ elemsD Sv ∧
    e.2.1 = (repairAttrs el s e.2.2).1

theorem idLookup_append {β : Type} (i : NodeId) : ∀ (a b : List (NodeId × β)),
    idLookup i (a ++ b) = (idLookup i a).or (idLookup i b)
  | [], b => by simp [idLookup]
  | (j, x) :: a, b => by
    simp only [List.cons_append, idLookup]
    split
    · rfl
    · exact idLookup_append i a b

theorem idLookup_none {β : Type} (i : NodeId) : ∀ (a : List (NodeId × β)), i ∉ a.map Prod.fst →
    idLookup i a = none
  | [], _ => rfl
  | (j, x) :: a, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hj : ¬j = i := fun e => h.1 e.symm
    simp only [idLookup, hj, ite_false]
    exact idLookup_none i a h.2

theorem idLookup_mem {β : Type} (i : NodeId) {b : β} : ∀ (a : List (NodeId × β)),
    idLookup i a = some b → (i, b) ∈ a
  | [], h => by simp [idLookup] at h
  | (j, x) :: a, h => by
    simp only [idLookup] at h
    split at h
    · rename_i e; subst e; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (idLookup_mem i a h)

/-- Two states that agree on the identities of an instance give it the same DOM
    (sec-annex-d-ssr-full-update). -/
def HState.agree (st st' : HState V) (ids : List NodeId) : Prop :=
  ∀ i ∈ ids, idLookup i st.raws = idLookup i st'.raws ∧ idLookup i st.attrs = idLookup i st'.attrs

mutual
theorem realize_congr (st st' : HState V) : ∀ (x : Inst V), HState.agree st st' (Inst.ids x) →
    realize st x = realize st' x
  | .text _ _, _ => rfl
  | .raw id _ _, h => by simp only [realize, (h id (by simp [Inst.ids])).1]
  | .elem id ns tag d cs, h => by
    have h1 := (h id (by simp [Inst.ids])).2
    have h2 := realizeL_congr st st' cs (fun i hi => h i (by simp [Inst.ids, hi]))
    simp only [realize, h1, h2]
  | .none, _ => rfl
  | .ifb _ c, h => by simp only [realize]; exact realizeL_congr st st' c (fun i hi => h i (by simpa [Inst.ids] using hi))
  | .each items _ fb, h => by
    simp only [realize]
    rw [realizeL_congr st st' items (fun i hi => h i (by simp [Inst.ids, hi])),
      realizeL_congr st st' fb (fun i hi => h i (by simp [Inst.ids, hi]))]
  | .item _ c, h => by simp only [realize]; exact realizeL_congr st st' c (fun i hi => h i (by simpa [Inst.ids] using hi))
  | .key _ c, h => by simp only [realize]; exact realizeL_congr st st' c (fun i hi => h i (by simpa [Inst.ids] using hi))
  | .await _ c, h => by simp only [realize]; exact realizeL_congr st st' c (fun i hi => h i (by simpa [Inst.ids] using hi))
  | .call _ c, h => by simp only [realize]; exact realizeL_congr st st' c (fun i hi => h i (by simpa [Inst.ids] using hi))
  | .comp c, h => by simp only [realize]; exact realizeL_congr st st' c (fun i hi => h i (by simpa [Inst.ids] using hi))
  | .dyn _ c, h => by simp only [realize]; exact realizeL_congr st st' c (fun i hi => h i (by simpa [Inst.ids] using hi))
  | .boundary _ c, h => by simp only [realize]; exact realizeL_congr st st' c (fun i hi => h i (by simpa [Inst.ids] using hi))

theorem realizeL_congr (st st' : HState V) : ∀ (xs : List (Inst V)), HState.agree st st' (Inst.idsL xs) →
    realizeL st xs = realizeL st' xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [realizeL]
    rw [realize_congr st st' x (fun i hi => h i (by simp [Inst.idsL, hi])),
      realizeL_congr st st' xs (fun i hi => h i (by simp [Inst.idsL, hi]))]
end

theorem agree_append_left (a b : HState V) (ids : List NodeId) (h : ∀ i ∈ ids, i ∉ b.keys) :
    HState.agree (a.append b) a ids := by
  intro i hi
  have hb := h i hi
  simp only [HState.keys, List.mem_append, not_or] at hb
  simp only [HState.append, idLookup_append, idLookup_none i _ hb.1, idLookup_none i _ hb.2,
    Option.or_none, and_self]

theorem agree_append_right (a b : HState V) (ids : List NodeId) (h : ∀ i ∈ ids, i ∉ a.keys) :
    HState.agree (a.append b) b ids := by
  intro i hi
  have ha := h i hi
  simp only [HState.keys, List.mem_append, not_or] at ha
  simp only [HState.append, idLookup_append, idLookup_none i _ ha.1, idLookup_none i _ ha.2,
    Option.none_or, and_self]

/-- `patchAttrs` without a change of the client attributes keeps the DOM attributes
    (sec-annex-d-ssr-full-update). -/
theorem patchAttrs_self (dom old : List (Str × Str)) : patchAttrs dom old old = dom := by
  unfold patchAttrs
  have hf : (fun (acc : List (Str × Str)) k => if attrLookup k old = attrLookup k old then acc
      else putAttr acc k (attrLookup k old)) = (fun acc _ => acc) := by
    funext acc k; simp
  rw [hf]
  generalize (old ++ old).map Prod.fst = names
  induction names generalizing dom with
  | nil => rfl
  | cons n names ih => exact ih dom

theorem arel3_nil_right {L : Type} {R : Str → List (Str × Str) → List (Str × Str) → List (Str × Str) → Prop}
    {X S : List (DNode L)} (h : ARel3 R X S []) : X = [] ∧ S = [] := by
  cases h; exact ⟨rfl, rfl⟩

theorem stOK_mono {xs ys : List (Inst V)} {Sv Sv' : List (DNode (Lis V))} {st : HState V}
    (h : StOK xs Sv st) (hx : ∀ e ∈ Inst.elemAttrsL xs, e ∈ Inst.elemAttrsL ys)
    (hs : ∀ e ∈ elemsD Sv, e ∈ elemsD Sv') : StOK ys Sv' st := by
  intro e he
  obtain ⟨el, s, h1, h2, h3⟩ := h e he
  exact ⟨el, s, hx _ h1, hs _ h2, h3⟩

theorem stOK_append {xs : List (Inst V)} {Sv : List (DNode (Lis V))} {a b : HState V}
    (ha : StOK xs Sv a) (hb : StOK xs Sv b) : StOK xs Sv (a.append b) := by
  intro e he
  simp only [HState.append, List.mem_append] at he
  rcases he with he | he
  · exact ha e he
  · exact hb e he

theorem elemsD_append {L : Type} : ∀ (a b : List (DNode L)), elemsD (a ++ b) = elemsD a ++ elemsD b
  | [], _ => by simp [elemsD]
  | .element _ n a _ cs :: xs, b => by simp [elemsD, elemsD_append xs b]
  | .text _ :: xs, b => by simp [elemsD, elemsD_append xs b]
  | .comment _ :: xs, b => by simp [elemsD, elemsD_append xs b]
  | .raw _ :: xs, b => by simp [elemsD, elemsD_append xs b]

theorem keys_append_mem (a b : HState V) (i : NodeId) (h : i ∈ (a.append b).keys) :
    i ∈ a.keys ∨ i ∈ b.keys := by
  simp only [HState.keys, HState.append, List.map_append, List.mem_append] at h ⊢
  rcases h with (h | h) | (h | h)
  · exact .inl (.inl h)
  · exact .inr (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inr h)

section arel3
variable {L : Type} {R : Str → List (Str × Str) → List (Str × Str) → List (Str × Str) → Prop}

theorem arel3_text {t : Str} {D S : List (DNode L)} (h : ARel3 R D S [.text t]) : D = [.text t] := by
  generalize e : ([.text t] : List (DNode L)) = Y at h
  cases h with
  | nil => cases e
  | text h =>
    simp only [List.cons.injEq, DNode.text.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [(arel3_nil_right h).1]
  | created h =>
    simp only [List.cons.injEq, DNode.text.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [(arel3_nil_right h).1]
  | comment h => simp at e
  | raw h => simp at e
  | elem _ _ h => simp at e

theorem arel3_elem {ns : Ns} {n : Str} {b : List (Str × Str)} {ls : List L} {cs' D S : List (DNode L)}
    (h : ARel3 R D S [.element ns n b ls cs']) :
    ∃ a s ls' cs css, D = [.element ns n a ls cs] ∧ S = [.element ns n s ls' css] ∧ R n s a b ∧
      ARel3 R cs css cs' := by
  generalize e : ([.element ns n b ls cs'] : List (DNode L)) = Y at h
  cases h with
  | nil => cases e
  | text h => simp at e
  | created h => simp at e
  | comment h => simp at e
  | raw h => simp at e
  | elem hr hc h =>
    simp only [List.cons.injEq, DNode.element.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := arel3_nil_right h
    exact ⟨_, _, _, _, _, rfl, rfl, hr, hc⟩

end arel3

mutual
/-- **The state that hydration leaves gives the hydrated DOM** (hydrate.html.kept,
    hydrate.attribute.repair; sec-annex-d-ssr-full-update): when the hydrated nodes `D` of an
    instance, the target's nodes `Sv` and its client's DOM are related by `ARel3` and its
    identities are distinct, `realize` of `stOf` is `D`, the state has entries only for the
    identities of the instance, and its attribute entries are those of `StOK`. -/
theorem realize_stOf : ∀ (x : Inst V) (D Sv : List (DNode (Lis V))),
    ARel3 RepairedFrom D Sv (realize HState.clean x) → (Inst.ids x).Nodup →
    realize (stOf x D) x = D ∧ (∀ i ∈ (stOf x D).keys, i ∈ Inst.ids x) ∧ StOK [x] Sv (stOf x D)
  | .text id s, D, Sv, h, _ => by
    have hD : D = [.text s.toList] := arel3_text h
    subst hD
    exact ⟨rfl, by simp [stOf, HState.keys, HState.clean], by simp [StOK, stOf, HState.clean]⟩
  | .raw id v s, D, Sv, _, _ => by
    refine ⟨by simp [realize, stOf, idLookup], by simp [stOf, HState.keys, Inst.ids],
      by simp [StOK, stOf]⟩
  | .elem id ns tag d cs, D, Sv, h, hn => by
    by_cases hsp : isSpecialTag tag = true
    · have hr : realize HState.clean (.elem id ns tag d cs : Inst V) = [] := by simp [realize, hsp]
      rw [hr] at h
      obtain ⟨rfl, rfl⟩ := arel3_nil_right h
      exact ⟨by simp [realize, hsp], by simp [stOf, hsp, HState.keys, HState.clean],
        by simp [StOK, stOf, hsp, HState.clean]⟩
    · have hr : realize HState.clean (.elem id ns tag d cs : Inst V) =
          [.element ns tag.toList (dAttrs d) d.listeners (realizeL HState.clean cs)] := by
        simp [realize, hsp, idLookup, HState.clean]
      rw [hr] at h
      obtain ⟨a, s, ls', kids, css, rfl, rfl, hR, hk⟩ := arel3_elem h
      simp only [Inst.ids, List.nodup_cons] at hn
      obtain ⟨ih1, ih2, ih3⟩ := realizeL_stOf cs kids css hk hn.2
      have hst : stOf (.elem id ns tag d cs) [.element ns tag.toList a d.listeners kids] =
          ⟨(stOfL cs kids).raws, (id, (a, dAttrs d)) :: (stOfL cs kids).attrs⟩ := by
        simp [stOf, hsp]
      rw [hst]
      refine ⟨?_, ?_, ?_⟩
      · have hag : HState.agree ⟨(stOfL cs kids).raws, (id, (a, dAttrs d)) :: (stOfL cs kids).attrs⟩
            (stOfL cs kids) (Inst.idsL cs) := by
          intro i hi
          have : ¬id = i := fun e => hn.1 (e ▸ hi)
          simp [idLookup, this]
        have hp : patchAttrs a (dAttrs d) (dAttrs d) = a := patchAttrs_self _ _
        simp only [realize, hsp, Bool.false_eq_true, ite_false, idLookup, ite_true,
          realizeL_congr _ _ cs hag, ih1, hp]
      · intro i hi
        simp only [HState.keys, List.map_cons, List.mem_append, List.mem_cons] at hi
        simp only [Inst.ids, List.mem_cons]
        rcases hi with hi | hi | hi
        · exact .inr (ih2 i (by simp [HState.keys, hi]))
        · exact .inl hi
        · exact .inr (ih2 i (by simp [HState.keys, hi]))
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨tag.toList, s, by simp [Inst.elemAttrsL, Inst.elemAttrs, hsp], by simp [elemsD], hR⟩
        · obtain ⟨el, s', h1, h2, h3⟩ := ih3 e he
          exact ⟨el, s', by simp [Inst.elemAttrsL, Inst.elemAttrs, hsp, h1],
            by simp [elemsD, h2], h3⟩
  | .none, D, Sv, h, _ => by
    obtain ⟨rfl, rfl⟩ := arel3_nil_right (show ARel3 RepairedFrom D Sv [] from h)
    exact ⟨rfl, by simp [stOf, HState.keys, HState.clean], by simp [StOK, stOf, HState.clean]⟩
  | .ifb t c, D, Sv, h, hn => by
    obtain ⟨h1, h2, h3⟩ := realizeL_stOf c D Sv h hn
    exact ⟨h1, h2, stOK_mono h3 (by simp [Inst.elemAttrsL, Inst.elemAttrs]) (fun _ h => h)⟩
  | .each items fbOn fb, D, Sv, h, hn => by
    have hr : realize HState.clean (.each items fbOn fb : Inst V) =
        realizeL HState.clean items ++ realizeL HState.clean fb := by simp [realize]
    rw [hr] at h
    obtain ⟨D1, D2, S1, S2, rfl, rfl, h1, h2⟩ := ARel3.split _ _ h
    have hl := ARel3.length h1
    have ht : (D1 ++ D2).take (realizeL HState.clean items).length = D1 := by rw [← hl]; simp
    have hd : (D1 ++ D2).drop (realizeL HState.clean items).length = D2 := by rw [← hl]; simp
    simp only [Inst.ids, List.nodup_append] at hn
    obtain ⟨a1, a2, a3⟩ := realizeL_stOf items D1 S1 h1 hn.1
    obtain ⟨b1, b2, b3⟩ := realizeL_stOf fb D2 S2 h2 hn.2.1
    have hst : stOf (.each items fbOn fb) (D1 ++ D2) = (stOfL items D1).append (stOfL fb D2) := by
      simp only [stOf, ht, hd]
    rw [hst]
    refine ⟨?_, ?_, ?_⟩
    · simp only [realize]
      rw [realizeL_congr _ _ items (agree_append_left _ _ _ (fun i hi hk => hn.2.2 i hi i (b2 i hk) rfl)),
        realizeL_congr _ _ fb (agree_append_right _ _ _ (fun i hi hk => hn.2.2 i (a2 i hk) i hi rfl)),
        a1, b1]
    · intro i hi
      simp only [Inst.ids, List.mem_append]
      rcases keys_append_mem _ _ i hi with hi | hi
      · exact .inl (a2 i hi)
      · exact .inr (b2 i hi)
    · refine stOK_append (stOK_mono a3 ?_ ?_) (stOK_mono b3 ?_ ?_)
      · intro e he; simp [Inst.elemAttrsL, Inst.elemAttrs, he]
      · intro e he; simp [elemsD_append, he]
      · intro e he; simp [Inst.elemAttrsL, Inst.elemAttrs, he]
      · intro e he; simp [elemsD_append, he]
  | .item k c, D, Sv, h, hn => by
    obtain ⟨h1, h2, h3⟩ := realizeL_stOf c D Sv h hn
    exact ⟨h1, h2, stOK_mono h3 (by simp [Inst.elemAttrsL, Inst.elemAttrs]) (fun _ h => h)⟩
  | .key k c, D, Sv, h, hn => by
    obtain ⟨h1, h2, h3⟩ := realizeL_stOf c D Sv h hn
    exact ⟨h1, h2, stOK_mono h3 (by simp [Inst.elemAttrsL, Inst.elemAttrs]) (fun _ h => h)⟩
  | .await b c, D, Sv, h, hn => by
    obtain ⟨h1, h2, h3⟩ := realizeL_stOf c D Sv h hn
    exact ⟨h1, h2, stOK_mono h3 (by simp [Inst.elemAttrsL, Inst.elemAttrs]) (fun _ h => h)⟩
  | .call k c, D, Sv, h, hn => by
    obtain ⟨h1, h2, h3⟩ := realizeL_stOf c D Sv h hn
    exact ⟨h1, h2, stOK_mono h3 (by simp [Inst.elemAttrsL, Inst.elemAttrs]) (fun _ h => h)⟩
  | .comp c, D, Sv, h, hn => by
    obtain ⟨h1, h2, h3⟩ := realizeL_stOf c D Sv h hn
    exact ⟨h1, h2, stOK_mono h3 (by simp [Inst.elemAttrsL, Inst.elemAttrs]) (fun _ h => h)⟩
  | .dyn t c, D, Sv, h, hn => by
    obtain ⟨h1, h2, h3⟩ := realizeL_stOf c D Sv h hn
    exact ⟨h1, h2, stOK_mono h3 (by simp [Inst.elemAttrsL, Inst.elemAttrs]) (fun _ h => h)⟩
  | .boundary f c, D, Sv, h, hn => by
    obtain ⟨h1, h2, h3⟩ := realizeL_stOf c D Sv h hn
    exact ⟨h1, h2, stOK_mono h3 (by simp [Inst.elemAttrsL, Inst.elemAttrs]) (fun _ h => h)⟩

/-- `realize_stOf` for a list of instances (sec-annex-d-ssr-full-update). -/
theorem realizeL_stOf : ∀ (xs : List (Inst V)) (D Sv : List (DNode (Lis V))),
    ARel3 RepairedFrom D Sv (realizeL HState.clean xs) → (Inst.idsL xs).Nodup →
    realizeL (stOfL xs D) xs = D ∧ (∀ i ∈ (stOfL xs D).keys, i ∈ Inst.idsL xs) ∧
      StOK xs Sv (stOfL xs D)
  | [], D, Sv, h, _ => by
    obtain ⟨rfl, rfl⟩ := arel3_nil_right (show ARel3 RepairedFrom D Sv [] from h)
    exact ⟨rfl, by simp [stOfL, HState.keys, HState.clean], by simp [StOK, stOfL, HState.clean]⟩
  | x :: xs, D, Sv, h, hn => by
    have hr : realizeL HState.clean (x :: xs) = realize HState.clean x ++ realizeL HState.clean xs := rfl
    rw [hr] at h
    obtain ⟨D1, D2, S1, S2, rfl, rfl, h1, h2⟩ := ARel3.split _ _ h
    have hl := ARel3.length h1
    have ht : (D1 ++ D2).take (realize HState.clean x).length = D1 := by rw [← hl]; simp
    have hd : (D1 ++ D2).drop (realize HState.clean x).length = D2 := by rw [← hl]; simp
    simp only [Inst.idsL, List.nodup_append] at hn
    obtain ⟨a1, a2, a3⟩ := realize_stOf x D1 S1 h1 hn.1
    obtain ⟨b1, b2, b3⟩ := realizeL_stOf xs D2 S2 h2 hn.2.1
    have hst : stOfL (x :: xs) (D1 ++ D2) = (stOf x D1).append (stOfL xs D2) := by
      simp only [stOfL, ht, hd]
    rw [hst]
    refine ⟨?_, ?_, ?_⟩
    · simp only [realizeL]
      rw [realize_congr _ _ x (agree_append_left _ _ _ (fun i hi hk => hn.2.2 i hi i (b2 i hk) rfl)),
        realizeL_congr _ _ xs (agree_append_right _ _ _ (fun i hi hk => hn.2.2 i (a2 i hk) i hi rfl)),
        a1, b1]
    · intro i hi
      simp only [Inst.idsL, List.mem_append]
      rcases keys_append_mem _ _ i hi with hi | hi
      · exact .inl (a2 i hi)
      · exact .inr (b2 i hi)
    · refine stOK_append (stOK_mono a3 ?_ ?_) (stOK_mono b3 ?_ ?_)
      · intro e he; simp only [Inst.elemAttrsL, List.append_nil] at he; simp [Inst.elemAttrsL, he]
      · intro e he; simp [elemsD_append, he]
      · intro e he; simp [Inst.elemAttrsL, he]
      · intro e he; simp [elemsD_append, he]
end

section hydration
variable (P : Prog) (S : SCtx V) (M : Markers) (hM : M.OK)
include hM

/-- **The state that hydration leaves** (api.hydrate.adopt, hydrate.attribute.repair,
    hydrate.html.kept; sec-annex-d-ssr-full-update): under the hypotheses of `hydrate_ssr_all`,
    and when the identities of the instance are distinct, the hydrated target without markers is
    the nodes around `realizeL st is` for the state `st = stOfL is …` built from the hydrated
    nodes, and each attribute entry of `st` is an element of the instance with the client
    attributes it had, whose DOM attributes `repairAttrs` gives from the attributes of an element
    of the same name in the target. The updates of `realize` therefore start from the DOM that
    hydration leaves. -/
theorem hydrate_state (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (A H before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hA : ARel AnyAttrs A (dStripL (srvOfL M is))) (hH : ARel AnyAttrs H (dHeadL M (srvOfL M is)))
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hn : (Inst.idsL is).Nodup) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root A ++ after)
        (headBefore ++ H ++ headAfter) recover = .hydrated is body head log ∧
      ∃ st, stripList body = stripList before ++ realizeL st is ++ stripList after ∧
        StOK is (stripList A) st := by
  obtain ⟨kids, head, log, h1, h2⟩ :=
    hydrate_ssr_kids P S M hM g n sc ns is A H before after headBefore headAfter recover h ht hA hH hb hhb
  rw [← realizeL_clean] at h2
  obtain ⟨r1, -, r3⟩ := realizeL_stOf is (stripList kids) (stripList A) h2 hn
  refine ⟨_, head, log, h1, stOfL is (stripList kids), ?_, r3⟩
  simp [stripList_append, stripList, stripNode, r1]

/-- **Server rendering, hydration, and the state it leaves** (sec-annex-d-ssr-full-update): under
    the hypotheses of `ssr_hydrate_all`, with distinct identities, hydrating the parsed server
    output leaves the DOM `realizeL st is` between the surrounding nodes, for a state `st` whose
    attribute entries are repaired from the attributes of the parsed server output. -/
theorem ssr_hydrate_state (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (out : List (DNode (Lis V))) (before after headBefore headAfter : List (DNode (Lis V)))
    (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) (hn : (Inst.idsL is).Nodup) :
    ∃ bodyNodes headNodes, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ∃ st, stripList body = stripList before ++ realizeL st is ++ stripList after ∧
          StOK is (stripList (parseHtml (serList bodyNodes) : List (DNode (Lis V)))) st := by
  have hsh := sRender_shape P S M g n [] sc ns is out h hs hh hf
  refine ⟨rootOut M .root (dStripL out), dHeadL M out,
    by simp only [ssrTree, bind_ok_eq hs]; rfl, ?_⟩
  rw [parse_serialize _ hwf]
  obtain ⟨body, head, log, h1, st, h2, h3⟩ :=
    hydrate_state P S M hM g n sc ns is (dStripL out) (dHeadL M out) before after headBefore
      headAfter recover h ht (ARel.dstrip hsh) (ARel.dHead M hsh) hb hhb hn
  have e : stripList (rootOut M .root (dStripL out)) = stripList (dStripL out) := by
    simp [rootOut, stripList_append, stripList, stripNode]
  exact ⟨body, head, log, h1, st, h2, by rw [e]; exact h3⟩

end hydration

/-- **An element after hydration and its first update** (hydrate.attribute.repair,
    attr.runtime.hydration-src, attr.runtime.update; sec-annex-d-ssr-full-update): in the state
    that hydration leaves (`StOK`, as `hydrate_state` gives it), an element that an update keeps
    under its identity has the client's listeners and children, and attributes that
    `patchAttrs` gives from the repaired server attributes; when names occur once, each attribute
    has the value of `hydrated_attr_value`: the new client value, except an attribute of
    `keepsServerValue` whose client value did not change, which keeps the server value. -/
theorem hydrated_update_attr (st : HState V) (is : List (Inst V)) (Sv : List (DNode (Lis V)))
    (hst : StOK is Sv st) (id : NodeId) (dom old : List (Str × Str))
    (hid : idLookup id st.attrs = some (dom, old)) (ns : Ns) (tag : String) (d' : EData V)
    (cs' : List (Inst V)) (htag : isSpecialTag tag = false) :
    ∃ el s, (id, el, old) ∈ Inst.elemAttrsL is ∧ (el, s) ∈ elemsD Sv ∧
      realize st (.elem id ns tag d' cs') =
        [.element ns tag.toList (patchAttrs (repairAttrs el s old).1 old (dAttrs d')) d'.listeners
          (realizeL st cs')] ∧
      ((s.map Prod.fst).Nodup → (old.map Prod.fst).Nodup → ∀ k,
        attrLookup k (patchAttrs (repairAttrs el s old).1 old (dAttrs d')) =
          if keepsServerValue el k = true ∧ attrLookup k (dAttrs d') = attrLookup k old then
            attrLookup k s
          else attrLookup k (dAttrs d')) := by
  obtain ⟨el, s, h1, h2, h3⟩ := hst (id, (dom, old)) (idLookup_mem id _ hid)
  simp only at h1 h3
  refine ⟨el, s, h1, h2, ?_, fun hs hc k => hydrated_attr_value el s old (dAttrs d') k hs hc⟩
  simp only [realize, htag, Bool.false_eq_true, ite_false, hid, h3]

end SvelteSSR
