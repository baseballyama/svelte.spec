/-
  Annex D.7 (SvelteSSR): hydration followed by a run of updates of SvelteRender, end to end
  (sec-annex-d-ssr-ext-update).

  `SsrExtUpdate.lean` follows attributes and `{@html}` through instance lists `xss` that it takes
  as given. This file ties them to the machines:

  * `UpdRun`: the instance lists are those that `SvelteRender.update` produces, one update after
    the other, from the instance that hydration produced (sec-effects, sec-term-flush);
  * `HState.domSeq`: the DOM after each update, `realizeL` of the state that the previous updates
    left (`HState.advance`);
  * `realizeL_advance_self`: `advance` is the state that the DOM is in after the update: with the
    state advanced past an update, the same instances show the same DOM, so the next update
    starts from the DOM that this one left (a fixed point; the identities of the instance are
    distinct);
  * `hydrated_updates_attr`: in the state that hydration leaves (`StOK`), an element kept under
    its identity through a run of updates has, after the last update, the last client value of
    each attribute, except `src`, `srcset` and the `href` of `link` while their client value never
    changed since hydration, which keep the server value of the target (hydrate.attribute.repair,
    attr.runtime.hydration-src, attr.runtime.update);
  * `hydrate_then_updates`: under the hypotheses of `SpecM.hydrate_state` (the markers of the
    specification), hydration succeeds and leaves `realizeL st is`, every update of the run
    succeeds with the view of `render` (api.hydrate.interactive), and the DOM after each update
    is `domSeq`, in which every kept element has the attributes of `hydrated_updates_attr`.
  See spec/93-annex-d-formal/07-ssr.md (sec-annex-d-ssr-ext-update).
-/
import SvelteSSR.SsrExtUpdate
import SvelteSSR.SsrExtMarkersAll

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The state after an update is the DOM it leaves -/

theorem idLookup_advance_gen (st : HState V) (xs : List (Inst V)) (id : NodeId) :
    idLookup id (st.advance xs).attrs =
      (idLookup id st.attrs).map (fun p =>
        match idLookup id (Inst.elemAttrsL xs) with
        | some (_, new) => (patchAttrs p.1 p.2 new, new)
        | none => p) := by
  simp only [HState.advance]
  generalize st.attrs = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    simp only [List.map_cons]
    by_cases e : i = id
    · subst e
      cases h : idLookup i (Inst.elemAttrsL xs) with
      | none => simp [idLookup]
      | some q => obtain ⟨_, _⟩ := q; simp [idLookup]
    · have hk : ∀ (y : NodeId × (List (Str × Str) × List (Str × Str)))
          (ys : List (NodeId × (List (Str × Str) × List (Str × Str)))), y.1 ≠ id →
          idLookup id (y :: ys) = idLookup id ys := by
        intro y ys hy; simp [idLookup, hy]
      rw [hk _ _ (by cases idLookup i (Inst.elemAttrsL xs) <;> simp [e]), ih]
      simp [idLookup, e]

/-- Every element of the instances `all` is found under its identity in `elemAttrsL all`
    (sec-annex-d-ssr-ext-update): what distinct identities give. -/
def LookupOK (all : List (Inst V)) (es : List (NodeId × Str × List (Str × Str))) : Prop :=
  ∀ e ∈ es, idLookup e.1 (Inst.elemAttrsL all) = some e.2

mutual
theorem realize_advance_self (st : HState V) (all : List (Inst V)) :
    ∀ (x : Inst V), LookupOK all (Inst.elemAttrs x) → realize (st.advance all) x = realize st x
  | .text _ _, _ => rfl
  | .raw _ _ _, _ => rfl
  | .elem id ns tag d cs, h => by
    by_cases ht : isSpecialTag tag = true
    · simp [realize, ht]
    · have ht' : isSpecialTag tag = false := by simpa using ht
      have hl : LookupOK all (Inst.elemAttrsL cs) := fun e he => h e (by
        simp only [Inst.elemAttrs, ht', Bool.false_eq_true, ite_false]
        exact List.mem_cons_of_mem _ he)
      have hid : idLookup id (Inst.elemAttrsL all) = some (tag.toList, dAttrs d) :=
        h (id, tag.toList, dAttrs d) (by simp [Inst.elemAttrs, ht'])
      simp only [realize, ht', Bool.false_eq_true, ite_false, realizeL_advance_self st all cs hl,
        idLookup_advance_gen, hid]
      cases idLookup id st.attrs with
      | none => rfl
      | some p => simp [patchAttrs_self]
  | .none, _ => rfl
  | .ifb _ c, h => by simp only [realize]; exact realizeL_advance_self st all c h
  | .each items _ fb, h => by
    simp only [realize]
    rw [realizeL_advance_self st all items (fun e he => h e (by simp [Inst.elemAttrs, he])),
      realizeL_advance_self st all fb (fun e he => h e (by simp [Inst.elemAttrs, he]))]
  | .item _ c, h => by simp only [realize]; exact realizeL_advance_self st all c h
  | .key _ c, h => by simp only [realize]; exact realizeL_advance_self st all c h
  | .await _ c, h => by simp only [realize]; exact realizeL_advance_self st all c h
  | .call _ c, h => by simp only [realize]; exact realizeL_advance_self st all c h
  | .comp c, h => by simp only [realize]; exact realizeL_advance_self st all c h
  | .dyn _ c, h => by simp only [realize]; exact realizeL_advance_self st all c h
  | .boundary _ c, h => by simp only [realize]; exact realizeL_advance_self st all c h

theorem realizeL_advance_self (st : HState V) (all : List (Inst V)) :
    ∀ (xs : List (Inst V)), LookupOK all (Inst.elemAttrsL xs) →
      realizeL (st.advance all) xs = realizeL st xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [realizeL]
    rw [realize_advance_self st all x (fun e he => h e (by simp [Inst.elemAttrsL, he])),
      realizeL_advance_self st all xs (fun e he => h e (by simp [Inst.elemAttrsL, he]))]
end

mutual
theorem elemAttrs_ids_sub : ∀ (x : Inst V), List.Sublist ((Inst.elemAttrs x).map Prod.fst) (Inst.ids x)
  | .text _ _ => by simp [Inst.elemAttrs, Inst.ids]
  | .raw _ _ _ => by simp [Inst.elemAttrs, Inst.ids]
  | .elem id _ tag d cs => by
    simp only [Inst.elemAttrs, Inst.ids]
    split
    · exact List.nil_sublist _
    · simp only [List.map_cons]
      exact (elemAttrsL_ids_sub cs).cons_cons id
  | .none => by simp [Inst.elemAttrs, Inst.ids]
  | .ifb _ c => by simpa [Inst.elemAttrs, Inst.ids] using elemAttrsL_ids_sub c
  | .each items _ fb => by
    simp only [Inst.elemAttrs, Inst.ids, List.map_append]
    exact (elemAttrsL_ids_sub items).append (elemAttrsL_ids_sub fb)
  | .item _ c => by simpa [Inst.elemAttrs, Inst.ids] using elemAttrsL_ids_sub c
  | .key _ c => by simpa [Inst.elemAttrs, Inst.ids] using elemAttrsL_ids_sub c
  | .await _ c => by simpa [Inst.elemAttrs, Inst.ids] using elemAttrsL_ids_sub c
  | .call _ c => by simpa [Inst.elemAttrs, Inst.ids] using elemAttrsL_ids_sub c
  | .comp c => by simpa [Inst.elemAttrs, Inst.ids] using elemAttrsL_ids_sub c
  | .dyn _ c => by simpa [Inst.elemAttrs, Inst.ids] using elemAttrsL_ids_sub c
  | .boundary _ c => by simpa [Inst.elemAttrs, Inst.ids] using elemAttrsL_ids_sub c

theorem elemAttrsL_ids_sub : ∀ (xs : List (Inst V)), List.Sublist ((Inst.elemAttrsL xs).map Prod.fst) (Inst.idsL xs)
  | [] => by simp [Inst.elemAttrsL, Inst.idsL]
  | x :: xs => by
    simp only [Inst.elemAttrsL, Inst.idsL, List.map_append]
    exact (elemAttrs_ids_sub x).append (elemAttrsL_ids_sub xs)
end

theorem idLookup_of_nodup {β : Type} : ∀ (l : List (NodeId × β)), (l.map Prod.fst).Nodup →
    ∀ e ∈ l, idLookup e.1 l = some e.2
  | [], _, e, he => by simp at he
  | (i, b) :: l, hn, e, he => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp he with rfl | he
    · simp [idLookup]
    · have hi : i ≠ e.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem he)
      simp only [idLookup, hi, ite_false]
      exact idLookup_of_nodup l hn.2 e he

/-- Distinct identities give `LookupOK` (sec-annex-d-ssr-ext-update). -/
theorem lookupOK_of_nodup (xs : List (Inst V)) (hn : (Inst.idsL xs).Nodup) :
    LookupOK xs (Inst.elemAttrsL xs) :=
  idLookup_of_nodup _ ((elemAttrsL_ids_sub xs).nodup hn)

/-- **The state after an update is the DOM that the update leaves** (attr.runtime.update,
    sec-annex-d-ssr-ext-update): for instances with distinct identities, the state advanced past
    them shows, for the same instances, the DOM that the update showed. So `advance` records the
    DOM after the update, and the next update patches that DOM. -/
theorem realizeL_advance_fixed (st : HState V) (xs : List (Inst V)) (hn : (Inst.idsL xs).Nodup) :
    realizeL (st.advance xs) xs = realizeL st xs :=
  realizeL_advance_self st xs xs (lookupOK_of_nodup xs hn)

/-! ## Runs of updates -/

/-- The DOM after each update of a run (sec-annex-d-ssr-ext-update): the first update shows
    `realizeL st xs` from the state that hydration left, and each next one starts from the state
    advanced past the previous update. -/
def HState.domSeq (st : HState V) : List (List (Inst V)) → List (List (DNode (Lis V)))
  | [] => []
  | xs :: xss => realizeL st xs :: (st.advance xs).domSeq xss

/-- A run of updates of SvelteRender (sec-effects, sec-term-flush, sec-annex-d-ssr-ext-update):
    from the instance `is` of the fragment `ns`, the updates with the generations and scopes
    `steps`, one after the other, give the instances `xss`. -/
inductive UpdRun (P : Prog) (C : RCtx V) (fuel : Nat) (ns : List RNode) :
    List (Inst V) → List (Nat × Scope V) → List (List (Inst V)) → Prop
  | nil (is : List (Inst V)) : UpdRun P C fuel ns is [] []
  | step {is is' : List (Inst V)} {g : Nat} {sc : Scope V} {steps : List (Nat × Scope V)}
      {xss : List (List (Inst V))} :
      update P C g fuel [] sc ns is = .ok is' → UpdRun P C fuel ns is' steps xss →
      UpdRun P C fuel ns is ((g, sc) :: steps) (is' :: xss)

theorem domSeq_length (st : HState V) : ∀ (xss : List (List (Inst V))),
    (st.domSeq xss).length = xss.length
  | [] => rfl
  | _ :: xss => by simp [HState.domSeq, domSeq_length _ xss]

theorem domSeq_snoc (st : HState V) : ∀ (xss : List (List (Inst V))) (xs : List (Inst V)),
    st.domSeq (xss ++ [xs]) = st.domSeq xss ++ [realizeL (st.advanceSeq xss) xs]
  | [], xs => rfl
  | ys :: xss, xs => by
    simp only [List.cons_append, HState.domSeq, HState.advanceSeq, domSeq_snoc _ xss xs]

/-- Each update of a run has the view of `render` in its scope when the instance it updates is
    healthy (api.hydrate.interactive, sec-annex-d-ssr-ext-update). -/
def ViewsOK (P : Prog) (C : RCtx V) (fuel : Nat) (ns : List RNode) :
    List (Inst V) → List (Nat × Scope V) → List (List (Inst V)) → Prop
  | _, [], [] => True
  | is, (_, sc) :: steps, xs :: xss =>
    (Inst.healthyL is = true → render P C fuel sc ns = .ok (Inst.viewL xs)) ∧
      ViewsOK P C fuel ns xs steps xss
  | _, _, _ => False

/-- **Every update of a run has the view of `render`** (api.hydrate.interactive, sec-effects;
    sec-annex-d-ssr-ext-update): from a well-formed instance, each instance of a run of updates
    is well formed (`update_wf`) and, when the instance it updates is healthy, has the view that
    `render` gives in the scope of the update (`update_view`). -/
theorem updRun_views (P : Prog) (C : RCtx V) (fuel : Nat) (ns : List RNode) {is : List (Inst V)}
    {steps : List (Nat × Scope V)} {xss : List (List (Inst V))}
    (hr : UpdRun P C fuel ns is steps xss) (hw : WFs P ns is) :
    ViewsOK P C fuel ns is steps xss ∧ ∀ ys ∈ xss, WFs P ns ys := by
  induction hr with
  | nil => exact ⟨trivial, fun _ h => by simp at h⟩
  | @step is is' g sc steps xss hu _ ih =>
    have hw' := update_wf P C g fuel [] sc ns is is' hw hu
    obtain ⟨ih1, ih2⟩ := ih hw'
    refine ⟨⟨fun hh => ?_, ih1⟩, fun ys hy => ?_⟩
    · have hv := update_view P C g fuel [] sc ns is hw hh
      rw [hu] at hv
      cases hrr : render P C fuel sc ns with
      | error e => rw [hrr] at hv; cases hv
      | ok ts =>
        rw [hrr] at hv
        simp only [Except.map, Except.ok.injEq] at hv
        rw [hv]
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hw'
      · exact ih2 ys hy

/-- **An element after hydration and a run of updates** (hydrate.attribute.repair,
    attr.runtime.hydration-src, attr.runtime.update; sec-annex-d-ssr-ext-update): in the state
    that hydration leaves (`StOK`, as `hydrate_state` gives it), an element of identity `id`
    that the updates `xss` keep under its identity, rendered by the next update as
    `.elem id ns tag d cs`, shows after that update the attributes `A` of an element `el` of the
    hydrated instance whose target element had the attributes `s`; each attribute of `A` has the
    client value of that update, except an attribute of `keepsServerValue` whose client value
    never changed since hydration, which has the server value `s` gave it. Names occur once in
    `s` and in the client attributes at hydration. -/
theorem hydrated_updates_attr (st : HState V) (is : List (Inst V)) (Sv : List (DNode (Lis V)))
    (hst : StOK is Sv st) (id : NodeId) (dom old : List (Str × Str))
    (hid : idLookup id st.attrs = some (dom, old)) (xss : List (List (Inst V)))
    (hp : ∀ xs ∈ xss, ∃ el new, idLookup id (Inst.elemAttrsL xs) = some (el, new))
    (ns : Ns) (tag : String) (d : EData V) (cs : List (Inst V)) (htag : isSpecialTag tag = false) :
    ∃ el s A, (id, el, old) ∈ Inst.elemAttrsL is ∧ (el, s) ∈ elemsD Sv ∧
      realize (st.advanceSeq xss) (.elem id ns tag d cs) =
        [.element ns tag.toList A d.listeners (realizeL (st.advanceSeq xss) cs)] ∧
      ((s.map Prod.fst).Nodup → (old.map Prod.fst).Nodup → ∀ k,
        attrLookup k A =
          if keepsServerValue el k = true ∧
              ∀ x ∈ attrsOf id xss ++ [dAttrs d], attrLookup k x = attrLookup k old then
            attrLookup k s
          else attrLookup k (dAttrs d)) := by
  obtain ⟨el, s, h1, h2, h3⟩ := hst (id, (dom, old)) (idLookup_mem id _ hid)
  simp only at h1 h3
  refine ⟨el, s, _, h1, h2, realize_advanceSeq_elem st id dom old hid xss hp ns tag d cs htag, ?_⟩
  intro hs hc k
  rw [h3]
  have key : ∀ (L : List (List (Str × Str))) (hL : L ≠ []), L.getLast hL = dAttrs d →
      attrLookup k (patchSeq (repairAttrs el s old).1 old L).1 =
        if keepsServerValue el k = true ∧ ∀ x ∈ L, attrLookup k x = attrLookup k old then
          attrLookup k s
        else attrLookup k (dAttrs d) := by
    intro L hL hlast
    match L, hL, hlast with
    | c :: cs, _, hlast => rw [hydrated_attr_value_seq el s old c cs k hs hc, hlast]
  exact key _ (by simp) (by simp)

section e2e
variable (P : Prog) (S : SCtx V) (M : Markers) (hM : M.Spec)
include hM

/-- **Hydration, then a run of updates, end to end** (api.hydrate.adopt, api.hydrate.interactive,
    hydrate.attribute.repair, attr.runtime.hydration-src, attr.runtime.update, hydrate.html.kept;
    sec-annex-d-ssr-ext-update): under the hypotheses of `SpecM.hydrate_state` (the markers of the
    specification), hydrating the target succeeds with the instance `is` and leaves, between the
    surrounding nodes, `realizeL st is` for a state `st` recorded from the target (`StOK`). For
    every run of updates of SvelteRender from `is` (`UpdRun`), the DOM after the updates is
    `st.domSeq xss`: one DOM per update, the last one `realizeL` of the state advanced past the
    others; each update of a healthy instance has the view of `render` in its scope (`ViewsOK`);
    and each
    kept element has the attributes of `hydrated_updates_attr` there. -/
theorem hydrate_then_updates (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (A H before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hA : ARel AnyAttrs A (dStripL (srvOfL M is))) (hH : ARel AnyAttrs H (dHeadL M (srvOfL M is)))
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hn : (Inst.idsL is).Nodup) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root A ++ after)
        (headBefore ++ H ++ headAfter) recover = .hydrated is body head log ∧
      ∃ st, stripList body = stripList before ++ realizeL st is ++ stripList after ∧
        StOK is (stripList A) st ∧
        ∀ (C : RCtx V) (fuel : Nat) (steps : List (Nat × Scope V)) (xss : List (List (Inst V)))
          (xs : List (Inst V)), UpdRun P C fuel ns is steps (xss ++ [xs]) →
          ViewsOK P C fuel ns is steps (xss ++ [xs]) ∧
          st.domSeq (xss ++ [xs]) = st.domSeq xss ++ [realizeL (st.advanceSeq xss) xs] ∧
          ∀ (id : NodeId) (dom old : List (Str × Str)), idLookup id st.attrs = some (dom, old) →
            (∀ ys ∈ xss, ∃ el new, idLookup id (Inst.elemAttrsL ys) = some (el, new)) →
            ∀ (ns' : Ns) (tag : String) (d : EData V) (cs : List (Inst V)),
              isSpecialTag tag = false →
              ∃ el s A', (id, el, old) ∈ Inst.elemAttrsL is ∧ (el, s) ∈ elemsD (stripList A) ∧
                realize (st.advanceSeq xss) (.elem id ns' tag d cs) =
                  [.element ns' tag.toList A' d.listeners (realizeL (st.advanceSeq xss) cs)] ∧
                ((s.map Prod.fst).Nodup → (old.map Prod.fst).Nodup → ∀ k,
                  attrLookup k A' =
                    if keepsServerValue el k = true ∧
                        ∀ x ∈ attrsOf id xss ++ [dAttrs d], attrLookup k x = attrLookup k old then
                      attrLookup k s
                    else attrLookup k (dAttrs d)) := by
  obtain ⟨body, head, log, h1, st, h2, h3⟩ :=
    SpecM.hydrate_state P S M hM g n sc ns is A H before after headBefore headAfter recover h ht
      hA hH hb hhb hn
  refine ⟨body, head, log, h1, st, h2, h3, fun C fuel steps xss xs hr =>
    ⟨(updRun_views P C fuel ns hr (mount_wf P S.srv g n [] sc ns is h)).1, domSeq_snoc st xss xs, ?_⟩⟩
  intro id dom old hid hp ns' tag d cs htag
  exact hydrated_updates_attr st is (stripList A) h3 id dom old hid xss hp ns' tag d cs htag

end e2e

end SvelteSSR
