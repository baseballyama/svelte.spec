/-
  Annex D.7 (SvelteSSR): the hydrated DOM after any number of updates, with the server values
  that hydration kept (sec-annex-d-ssr-ext-update).

  `FullUpdate.lean` gives the DOM after the first update that follows hydration (`realize` of
  the state that hydration leaves); the state for the next update is not computed there. This
  file computes it: `HState.advance st xs` is the state after the DOM has become `realizeL st xs`
  (each element kept by identity gets, as DOM attributes, its patched attributes, and, as previous
  client attributes, those of `xs`; the nodes of an `{@html}` tag are kept by identity as
  before). Then:

  * `patchSeq_lookup`: after any sequence of updates, an attribute keeps its DOM value as long as
    its client value never changed, and has the last client value otherwise (attr.runtime.update);
  * `hydrated_attr_value_seq`: after hydration and any number of updates, an attribute has the
    last client value, except `src`, `srcset` and the `href` of `link` while their client value
    has not changed since hydration, which keep the server value (hydrate.attribute.repair,
    attr.runtime.hydration-src, attr.runtime.update);
  * `realize_advanceSeq_elem`: an element that every update keeps under its identity has, after
    the last one, the attributes of `patchSeq`;
  * `html_updates_keep`: an `{@html}` tag whose value stays strictly equal through any number of
    updates keeps the nodes that hydration kept (hydrate.html.kept, html-tag.update), and
    `html_update_replaces` covers the first update that changes it (hydrate.html.update).
  See spec/93-annex-d-formal/07-ssr.md (sec-annex-d-ssr-ext-update).
-/
import SvelteSSR.FullUpdate

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Attributes through a sequence of updates -/

/-- The DOM attributes and the client attributes of an element after a sequence of updates in
    which the client renders `cls` in turn (attr.runtime.update, sec-annex-d-ssr-ext-update):
    each update patches the DOM attributes from the previous client attributes to the new ones. -/
def patchSeq : List (Str × Str) → List (Str × Str) → List (List (Str × Str)) →
    List (Str × Str) × List (Str × Str)
  | dom, old, [] => (dom, old)
  | dom, old, c :: cs => patchSeq (patchAttrs dom old c) c cs

theorem patchSeq_snoc : ∀ (dom old : List (Str × Str)) (cs : List (List (Str × Str)))
    (c : List (Str × Str)),
    patchSeq dom old (cs ++ [c]) =
      (patchAttrs (patchSeq dom old cs).1 (patchSeq dom old cs).2 c, c)
  | _, _, [], _ => rfl
  | dom, old, c' :: cs, c => patchSeq_snoc (patchAttrs dom old c') c' cs c

/-- **An attribute through any number of updates** (attr.runtime.update;
    sec-annex-d-ssr-ext-update): after the updates in which the client renders `c :: cs`, the
    attribute `k` of the DOM keeps its value from before them when its client value never changed,
    and otherwise has the client value of the last update (absent when the client does not render
    it). -/
theorem patchSeq_lookup (k : Str) : ∀ (dom old : List (Str × Str)) (c : List (Str × Str))
    (cs : List (List (Str × Str))),
    attrLookup k (patchSeq dom old (c :: cs)).1 =
      if ∀ x ∈ c :: cs, attrLookup k x = attrLookup k old then attrLookup k dom
      else attrLookup k ((c :: cs).getLast (List.cons_ne_nil c cs))
  | dom, old, c, [] => by
    simp only [patchSeq, List.mem_singleton, forall_eq, List.getLast_singleton]
    by_cases h : attrLookup k c = attrLookup k old
    · rw [patchAttrs_same _ _ _ k h, ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [patchAttrs_changed _ _ _ k h, ite_eq_right_of_eq_false _ _ (eq_false h)]
  | dom, old, c, c' :: cs => by
    have ih := patchSeq_lookup k (patchAttrs dom old c) c c' cs
    simp only [patchSeq] at ih ⊢
    rw [ih]
    have hl : (c :: c' :: cs).getLast (List.cons_ne_nil c (c' :: cs)) =
        (c' :: cs).getLast (List.cons_ne_nil c' cs) := List.getLast_cons _
    rw [hl]
    by_cases h : attrLookup k c = attrLookup k old
    · rw [patchAttrs_same _ _ _ k h]
      have e : (∀ x ∈ c' :: cs, attrLookup k x = attrLookup k c) ↔
          (∀ x ∈ c :: c' :: cs, attrLookup k x = attrLookup k old) := by
        constructor
        · intro hx x hm
          rcases List.mem_cons.mp hm with e | e
          · rw [e, h]
          · rw [hx x e, h]
        · intro hx x hm
          rw [hx x (List.mem_cons_of_mem _ hm), h]
      by_cases ha : ∀ x ∈ c' :: cs, attrLookup k x = attrLookup k c
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true (e.mp ha))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_right_of_eq_false _ _ (eq_false (fun h' => ha (e.mpr h')))]
    · rw [patchAttrs_changed _ _ _ k h]
      have hn : ¬ ∀ x ∈ c :: c' :: cs, attrLookup k x = attrLookup k old :=
        fun hx => h (hx c (List.mem_cons_self ..))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
      by_cases ha : ∀ x ∈ c' :: cs, attrLookup k x = attrLookup k c
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
        exact (ha _ (List.getLast_mem _)).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]

/-- **An attribute after hydration and any number of updates** (hydrate.attribute.repair,
    attr.runtime.hydration-src, attr.runtime.update; sec-annex-d-ssr-ext-update): for an element
    that hydration claimed with server attributes `sv` while the client rendered `cl`, and that
    the updates after hydration keep while the client renders `c :: cs` in turn, the attribute
    `k` has, after the last update, the last client value, except when `k` is of
    `keepsServerValue` and its client value never changed since hydration: then it has the
    server value. Names occur once in `sv` and `cl`. -/
theorem hydrated_attr_value_seq (el : Str) (sv cl : List (Str × Str)) (c : List (Str × Str))
    (cs : List (List (Str × Str))) (k : Str)
    (hs : (sv.map Prod.fst).Nodup) (hc : (cl.map Prod.fst).Nodup) :
    attrLookup k (patchSeq (repairAttrs el sv cl).1 cl (c :: cs)).1 =
      if keepsServerValue el k = true ∧ ∀ x ∈ c :: cs, attrLookup k x = attrLookup k cl then
        attrLookup k sv
      else attrLookup k ((c :: cs).getLast (List.cons_ne_nil c cs)) := by
  rw [patchSeq_lookup, repairAttrs_lookup el sv cl k hs hc]
  by_cases ha : ∀ x ∈ c :: cs, attrLookup k x = attrLookup k cl
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
    by_cases hk : keepsServerValue el k = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, ha⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hk h.1))]
      exact (ha _ (List.getLast_mem _)).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_right_of_eq_false _ _ (eq_false (fun h => ha h.2))]

/-! ## The state after an update -/

/-- The state of the DOM after it has become `realizeL st xs` (sec-annex-d-ssr-ext-update): for
    each element of the state that `xs` keeps under its identity, the DOM attributes become the
    patched ones and the previous client attributes become those of `xs`; the other entries, and
    the kept nodes of `{@html}` tags, stay as they are. -/
def HState.advance (st : HState V) (xs : List (Inst V)) : HState V :=
  { st with attrs := st.attrs.map (fun e =>
      match idLookup e.1 (Inst.elemAttrsL xs) with
      | some (_, new) => (e.1, (patchAttrs e.2.1 e.2.2 new, new))
      | none => e) }

/-- The state after a sequence of updates (sec-annex-d-ssr-ext-update). -/
def HState.advanceSeq (st : HState V) : List (List (Inst V)) → HState V
  | [] => st
  | xs :: xss => (st.advance xs).advanceSeq xss

/-- The client attributes of the element of identity `id` in each instance list of a sequence
    (sec-annex-d-ssr-ext-update). -/
def attrsOf (id : NodeId) (xss : List (List (Inst V))) : List (List (Str × Str)) :=
  xss.map (fun xs => ((idLookup id (Inst.elemAttrsL xs)).map (·.2)).getD [])

theorem idLookup_advance (st : HState V) (xs : List (Inst V)) (id : NodeId)
    (dom old : List (Str × Str)) (hid : idLookup id st.attrs = some (dom, old)) (el : Str)
    (new : List (Str × Str)) (hx : idLookup id (Inst.elemAttrsL xs) = some (el, new)) :
    idLookup id (st.advance xs).attrs = some (patchAttrs dom old new, new) := by
  simp only [HState.advance]
  generalize st.attrs = l at hid
  induction l with
  | nil => simp [idLookup] at hid
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    simp only [idLookup] at hid
    simp only [List.map_cons]
    by_cases e : i = id
    · subst e
      simp only [ite_true, Option.some.injEq] at hid
      subst hid
      simp [idLookup, hx]
    · simp only [e, ite_false] at hid
      have : idLookup id [match idLookup i (Inst.elemAttrsL xs) with
          | some (_, new) => (i, (patchAttrs b.1 b.2 new, new))
          | none => (i, b)] = none := by
        cases idLookup i (Inst.elemAttrsL xs) with
        | none => simp [idLookup, e]
        | some p => simp [idLookup, e]
      have hcons : ∀ (y : NodeId × (List (Str × Str) × List (Str × Str)))
          (ys : List (NodeId × (List (Str × Str) × List (Str × Str)))), y.1 ≠ id →
          idLookup id (y :: ys) = idLookup id ys := by
        intro y ys hy
        simp [idLookup, hy]
      rw [hcons _ _ (by cases idLookup i (Inst.elemAttrsL xs) <;> simp [e])]
      exact ih hid

theorem idLookup_advanceSeq (id : NodeId) : ∀ (xss : List (List (Inst V))) (st : HState V)
    (dom old : List (Str × Str)), idLookup id st.attrs = some (dom, old) →
    (∀ xs ∈ xss, ∃ el new, idLookup id (Inst.elemAttrsL xs) = some (el, new)) →
    idLookup id (st.advanceSeq xss).attrs = some (patchSeq dom old (attrsOf id xss))
  | [], st, dom, old, hid, _ => by simpa [HState.advanceSeq, attrsOf, patchSeq] using hid
  | xs :: xss, st, dom, old, hid, hp => by
    obtain ⟨el, new, hx⟩ := hp xs (List.mem_cons_self ..)
    have h1 := idLookup_advance st xs id dom old hid el new hx
    have ih := idLookup_advanceSeq id xss (st.advance xs) _ _ h1
      (fun ys hy => hp ys (List.mem_cons_of_mem _ hy))
    simp only [HState.advanceSeq, attrsOf, List.map_cons, hx, Option.map_some, Option.getD_some,
      patchSeq]
    exact ih

/-- **An element through any number of updates** (attr.runtime.update, hydrate.attribute.repair;
    sec-annex-d-ssr-ext-update): in a state of the DOM in which the element of identity `id` has
    DOM attributes `dom` and previous client attributes `old` (after hydration, `hydrate_state`),
    when the updates whose instances are `xss` all keep the element under its identity, the DOM
    after the next update, in the state that these updates leave, has for that element the
    attributes of `patchSeq` over the client attributes of every update, the last one included. -/
theorem realize_advanceSeq_elem (st : HState V) (id : NodeId) (dom old : List (Str × Str))
    (hid : idLookup id st.attrs = some (dom, old)) (xss : List (List (Inst V)))
    (hp : ∀ xs ∈ xss, ∃ el new, idLookup id (Inst.elemAttrsL xs) = some (el, new))
    (ns : Ns) (tag : String) (d : EData V) (cs : List (Inst V)) (htag : isSpecialTag tag = false) :
    realize (st.advanceSeq xss) (.elem id ns tag d cs) =
      [.element ns tag.toList (patchSeq dom old (attrsOf id xss ++ [dAttrs d])).1 d.listeners
        (realizeL (st.advanceSeq xss) cs)] := by
  simp only [realize, htag, Bool.false_eq_true, ite_false,
    idLookup_advanceSeq id xss st dom old hid hp, patchSeq_snoc]

/-! ## `{@html}` through a sequence of updates -/

theorem advance_raws (st : HState V) (xs : List (Inst V)) : (st.advance xs).raws = st.raws := rfl

theorem advanceSeq_raws : ∀ (st : HState V) (xss : List (List (Inst V))),
    (st.advanceSeq xss).raws = st.raws
  | _, [] => rfl
  | st, xs :: xss => by simp only [HState.advanceSeq]; rw [advanceSeq_raws]; rfl

/-- A run of updates of an `{@html}` tag (html-tag.update, sec-annex-d-ssr-ext-update): from
    the instance `x`, the updates of SvelteRender in the generations `gs` give the instance `y`,
    each with a value strictly equal to the previous one. -/
inductive HtmlRun (P : Prog) (C : RCtx V)
    (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (e : Js) : Inst V → List Nat → Inst V → Prop
  | nil (x : Inst V) : HtmlRun P C callM callU p sc e x [] x
  | step {id : NodeId} {v0 : V} {s0 : String} {g : Nat} {gs : List Nat} {x y : Inst V} :
      uNode P C g callM callU p sc (.html e) (.raw id v0 s0) = .ok x →
      (∀ id' v s, x = .raw id' v s → C.strictEq v0 v = true) →
      HtmlRun P C callM callU p sc e x gs y → HtmlRun P C callM callU p sc e (.raw id v0 s0) (g :: gs) y

theorem htmlRun_id (P : Prog) (C : RCtx V)
    (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (e : Js) {x : Inst V} {gs : List Nat} {y : Inst V}
    (h : HtmlRun P C callM callU p sc e x gs y) :
    ∀ id v0 s0, x = .raw id v0 s0 → ∃ v s, y = .raw id v s := by
  induction h with
  | nil x => intro id v0 s0 hx; exact ⟨v0, s0, hx⟩
  | @step id1 v1 s1 g gs x y hu hq _ ih =>
    intro id v0 s0 hx
    simp only [Inst.raw.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨v, s, hxv⟩ := uNode_html_keep P C g callM callU p sc e id1 v1 s1 x hu
    have hq' := hq _ v s hxv
    rw [hq'] at hxv
    exact ih id1 v s hxv

/-- **An unchanged `{@html}` value keeps the server's nodes through any number of updates**
    (hydrate.html.kept, html-tag.update; sec-annex-d-ssr-ext-update): when hydration kept the
    nodes `kept` of an `{@html}` tag of identity `id`, a run of updates of SvelteRender whose
    values stay strictly equal keeps the identity, so after any number of them the tag still
    shows `kept`, in the state that the updates leave (`advanceSeq`, for any instances of the
    intermediate updates). The first update with a value that is not strictly equal replaces the
    nodes (`html_update_replaces`, hydrate.html.update). -/
theorem html_updates_keep (P : Prog) (C : RCtx V)
    (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) (e : Js) (st : HState V) (id : NodeId)
    (kept : List (DNode (Lis V))) (hk : idLookup id st.raws = some kept) (v0 : V) (s0 : String)
    (gs : List Nat) (y : Inst V) (hr : HtmlRun P C callM callU p sc e (.raw id v0 s0) gs y)
    (xss : List (List (Inst V))) :
    realize (st.advanceSeq xss) y = kept := by
  obtain ⟨v, s, rfl⟩ := htmlRun_id P C callM callU p sc e hr id v0 s0 rfl
  simp [realize, advanceSeq_raws, hk]

end SvelteSSR
