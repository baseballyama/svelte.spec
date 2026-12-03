/-
  Annex D.7 (SvelteSSR): the parsed server output of any fragment related to the client's DOM by
  attribute value (sec-annex-d-ssr-int-attrs).

  `ssr_parse_all` (`SsrExtParse.lean`) relates the parsed server output to the client's DOM of
  `render` by shape only (`ARel AnyAttrs`). This file strengthens the relation to values:

  * `AttrsBy S` relates the attributes `a` of a server element and `b` of the client's element
    when both are computed from the same attribute list in the same scope, `a` by SerializeAttribute
    (`srvData`, sec-attribute-runtime-server, sec-serializeattribute) and `b` by ApplyAttribute
    (`attrsOf`, sec-attribute-runtime-client, sec-applyattribute);
  * `sRender_vals` proves, by mutual induction with `mount`, that the server output of any
    fragment is `srvOfL` of the client's instance up to `AttrsBy` (it strengthens `sRender_shape`);
  * `ssr_parse_values` composes it with `parse_serialize`: the parsed server output of any
    fragment and the client's DOM of `render` are related element by element by `AttrsBy`;
  * `srvFold_at`, `cliFold_at` and `attrsBy_value` read one attribute off both sides: its parsed
    value is SerializeAttribute of the value EvaluateAttributeValue gives (attr.server.serialize),
    and its client value is ApplyAttribute of that same evaluation (attr.runtime.static,
    attr.runtime.stringified, attr.runtime.nullish-removed); `attrsBy_string`, `attrsBy_nullish`
    and `attrsBy_boolean_truthy` state what this gives for a String value, a nullish value and
    a boolean attribute (attr.server.boolean, attr.server.nullish, attr.runtime.nullish-removed).
-/
import SvelteSSR.SsrExtParse
import SvelteSSR.FullUpdate

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The relation of attribute values -/

/-- The attributes `a` of a server element and `b` of the corresponding client element are
    computed from the same attribute list `as` in the same scope `sc` (sec-annex-d-ssr-int-attrs):
    `a` by SerializeAttribute of each EvaluateAttributeValue (`srvData`,
    sec-attribute-runtime-server, sec-serializeattribute, attr.server.serialize), and `b` by
    ApplyAttribute of each (`attrsOf` in the server's evaluation context,
    sec-attribute-runtime-client, sec-applyattribute). The relation does not use the element's
    name, and the namespace, tag, spread flag, scope and attribute list are quantified: a related
    pair comes from one attribute list in one scope, but the relation does not say that it is the
    element's own list in the program (`sRender_vals` uses the element's own at each position;
    `ssr_parse_values` keeps only their existence). -/
def AttrsBy (S : SCtx V) (_n : Str) (a b : List (Str × Str)) : Prop :=
  ∃ (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V) (as : List RAttr) (d d' : EData V),
    attrsOf S.srv spread sc as = .ok d ∧ srvData S ns tag spread sc as = .ok d' ∧
      a = dAttrs d' ∧ b = dAttrs d

/-- A list without elements is related to itself by any relation (sec-annex-d-ssr-int-attrs). -/
theorem ARel.refl_ne {L : Type} {R : Str → List (Str × Str) → List (Str × Str) → Prop} :
    ∀ (xs : List (DNode L)), noElems xs = true → ARel R xs xs
  | [], _ => .nil
  | .text _ :: xs, h => .text (ARel.refl_ne xs (by simpa [noElems] using h))
  | .comment _ :: xs, h => .comment (ARel.refl_ne xs (by simpa [noElems] using h))
  | .raw _ :: xs, h => .raw (ARel.refl_ne xs (by simpa [noElems] using h))
  | .element .. :: _, h => by simp [noElems] at h

section vals
variable (P : Prog) (S : SCtx V) (M : Markers) {L : Type}

theorem itemsOut_vals {parts : List (List (DNode L))} {items : List (Inst V)}
    (H : ∀ i (hi : i < parts.length), ∃ k c, items[i]? = some (.item k c) ∧
      ARel (AttrsBy S) parts[i] (srvOfL M c)) (hl : parts.length = items.length) :
    ARel (AttrsBy S) (itemsOut M parts) (srvItems M items) := by
  induction parts generalizing items with
  | nil => cases items with
    | nil => exact .nil
    | cons _ _ => simp at hl
  | cons pt parts ih =>
    cases items with
    | nil => simp at hl
    | cons it items =>
      obtain ⟨k, c, h0, hr⟩ := H 0 (by simp)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0
      simp only [itemsOut, srvItems, srvOf]
      refine ARel.append hr (.comment (ih (fun i hi => ?_) (by simpa using hl)))
      obtain ⟨k', c', h1, h2⟩ := H (i + 1) (by simpa using hi)
      exact ⟨k', c', by simpa using h1, by simpa using h2⟩

theorem mapR_vals {α : Type} (F : α × Nat → R V (Inst V)) (G : α → R V (List (DNode L)))
    (H : ∀ a j b out, F (a, j) = .ok b → G a = .ok out → Inst.healthy b = true →
      noFailedL M out = true → ∃ k c, b = .item k c ∧ ARel (AttrsBy S) out (srvOfL M c)) :
    ∀ (xs : List α) (i : Nat) (items : List (Inst V)) (parts : List (List (DNode L))),
      mapR F (indexed xs i) = .ok items → mapR G xs = .ok parts → Inst.healthyL items = true →
      noFailedL M (itemsOut M parts) = true →
      ARel (AttrsBy S) (itemsOut M parts) (srvItems M items)
  | [], i, items, parts, h, hg, _, _ => by
    cases h; cases hg; exact .nil
  | x :: xs, i, items, parts, h, hg, hh, hf => by
    simp only [indexed, mapR] at h hg
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨o, ho, hg⟩ := E.bind_ok hg
    obtain ⟨os, hos, hg⟩ := E.bind_ok hg
    cases E.pure_ok hg
    simp only [Inst.healthyL, Bool.and_eq_true] at hh
    simp only [itemsOut, noFailedL_append, noFailedL, Bool.and_eq_true] at hf
    obtain ⟨k, c, rfl, hr⟩ := H x i b o hb ho hh.1 hf.1
    simp only [itemsOut, srvItems, srvOf]
    exact ARel.append hr (.comment (mapR_vals F G H xs (i + 1) bs os hbs hos hh.2 hf.2.2))

variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (call : Scope V → List RNode → R V (List (DNode L)))
  (HM : ∀ p sc ns is out, callM p sc ns = .ok is → call sc ns = .ok out → Inst.healthyL is = true →
    noFailedL M out = true → ARel (AttrsBy S) out (srvOfL M is))
include HM

mutual
theorem sList_vals : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is : List (Inst V)) (out : List (DNode L)), mList P S.srv g callM p i sc ns = .ok is →
    sList P S M call sc ns = .ok out → Inst.healthyL is = true → noFailedL M out = true →
    ARel (AttrsBy S) out (srvOfL M is)
  | [], _, _, _, is, out, h, hs, _, _ => by cases h; cases hs; exact .nil
  | n :: ns, p, i, sc, is, out, h, hs, hh, hf => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sList] at hs
    obtain ⟨a', ha', hs⟩ := E.bind_ok hs
    obtain ⟨b', hb', hs⟩ := E.bind_ok hs
    cases E.pure_ok hs
    simp only [Inst.healthyL, Bool.and_eq_true] at hh
    simp only [noFailedL_append, Bool.and_eq_true] at hf
    simp only [srvOfL]
    exact ARel.append (sNode_vals n (i :: p) sc a a' ha ha' hh.1 hf.1)
      (sList_vals ns p (i + 1) sc b b' hb hb' hh.2 hf.2)

theorem sNode_vals : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V)
    (out : List (DNode L)), mNode P S.srv g callM p sc n = .ok x →
    sNode P S M call sc n = .ok out → Inst.healthy x = true → noFailedL M out = true →
    ARel (AttrsBy S) out (srvOf M x)
  | .text parts, p, sc, x, out, h, hs, _, _ => by
    simp only [mNode] at h
    obtain ⟨s, hs0, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode, bind_ok_eq hs0] at hs
    cases E.pure_ok hs
    exact ARel.refl_ne _ (by split <;> rfl)
  | .html e, p, sc, x, out, h, hs, _, _ => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨s, hs0, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode, bind_ok_eq hv, bind_ok_eq hs0] at hs
    cases E.pure_ok hs
    exact ARel.refl_ne _ (by simp only [blk1]; split <;> rfl)
  | .element ns tag as cs, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨d, hd, h⟩ := E.bind_ok h
    obtain ⟨s, hsc, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode] at hs
    obtain ⟨d', hd', hs⟩ := E.bind_ok hs
    simp only [bind_ok_eq hsc] at hs
    obtain ⟨k', hk', hs⟩ := E.bind_ok hs
    cases E.pure_ok hs
    simp only [Inst.healthy] at hh
    simp only [noFailedL, Bool.and_true] at hf
    exact .elem ⟨ns, tag, false, sc, as, d, d', hd, hd', rfl, rfl⟩ (sList_vals cs p 0 s k k' hk hk' hh hf) .nil
  | .dynamic ns te as cs, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hv] at hs
    cases ht : S.srv.truthy v
    · simp only [ht, Bool.false_eq_true, ite_false] at h hs
      cases E.pure_ok h
      cases E.pure_ok hs
      exact ARel.refl_ne _ rfl
    · simp only [ht, ite_true] at h hs
      cases hst : S.srv.string? v with
      | none => simp only [hst] at h; cases h
      | some t =>
        simp only [hst] at h hs
        obtain ⟨d, hd, h⟩ := E.bind_ok h
        obtain ⟨s, hsc, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨d', hd', hs⟩ := E.bind_ok hs
        simp only [bind_ok_eq hsc] at hs
        obtain ⟨k', hk', hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        simp only [Inst.healthy, Inst.healthyL, Bool.and_true] at hh
        have hf' := noFailedL_blk1 M _ _ hf
        simp only [noFailedL, Bool.and_true] at hf'
        simp only [srvOf, Option.isSome_some, ite_true, srvOfL, List.append_nil]
        exact ARel.blk M _ (.elem ⟨creationNs ns t, normTag (creationNs ns t) t, true, sc, as, d, d', hd, hd', rfl, rfl⟩ (sList_vals cs (0 :: p) 0 s k k' hk hk' hh hf') .nil)
  | .ifb t c a, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hv] at hs
    cases ht : S.srv.truthy v
    · simp only [ht, Bool.false_eq_true, ite_false] at h hs
      obtain ⟨s, hsc, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hsc] at hs
      obtain ⟨k', hk', hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      simp only [Inst.healthy] at hh
      exact ARel.blk M _ (sList_vals a p 0 s k k' hk hk' hh (noFailedL_blk1 M _ _ hf))
    · simp only [ht, ite_true] at h hs
      obtain ⟨s, hsc, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hsc] at hs
      obtain ⟨k', hk', hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      simp only [Inst.healthy] at hh
      exact ARel.blk M _ (sList_vals c p 0 s k k' hk hk' hh (noFailedL_blk1 M _ _ hf))
  | .each coll ctx idx key body fb, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨xs, hxs, h⟩ := E.bind_ok h
    obtain ⟨scs, hscs, h⟩ := E.bind_ok h
    obtain ⟨keys, -, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hv, bind_ok_eq hxs, bind_ok_eq hscs] at hs
    cases hd : hasDup S.srv.sameValueZero keys
    · simp only [hd, Bool.false_eq_true, ite_false] at h
      cases he : xs.isEmpty
      · simp only [he, Bool.false_eq_true, ite_false] at h hs
        obtain ⟨items, hitems, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨parts, hparts, hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        simp only [Inst.healthy, Inst.healthyL, Bool.and_true] at hh
        simp only [srvOf, Bool.false_eq_true, ite_false]
        refine .comment (ARel.append ?_ (.comment .nil))
        exact mapR_vals S M _ (fun s0 => do
            let s ← fragScope S.srv s0 body
            sList P S M call s body) (fun a j b o hb ho hb' hf' => by
          obtain ⟨s, hsc, hb⟩ := E.bind_ok hb
          obtain ⟨c, hc, hb⟩ := E.bind_ok hb
          cases E.pure_ok hb
          simp only [bind_ok_eq hsc] at ho
          simp only [Inst.healthy] at hb'
          exact ⟨_, c, rfl, sList_vals body _ 0 s c o hc ho hb' hf'⟩)
          scs 0 items parts hitems hparts hh (noFailedL_rootOut M _ _ hf)
      · simp only [he, ite_true] at h hs
        obtain ⟨s, hsc, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [bind_ok_eq hsc] at hs
        obtain ⟨k', hk', hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        simp only [Inst.healthy, Inst.healthyL, Bool.true_and] at hh
        simp only [srvOf, ite_true]
        exact ARel.blk M _ (sList_vals fb (0 :: p) 0 s k k' hk hk' hh (noFailedL_blk1 M _ _ hf))
    · simp only [hd, ite_true] at h
      cases h
  | .key e body, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨s, hsc, h⟩ := E.bind_ok h
    obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode, bind_ok_eq hsc] at hs
    obtain ⟨c', hc', hs⟩ := E.bind_ok hs
    cases E.pure_ok hs
    simp only [Inst.healthy] at hh
    exact ARel.blk M _ (sList_vals body p 0 s c c' hc hc' hh (noFailedL_blk1 M _ _ hf))
  | .await e pend tp tb cp cb hasCatch, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨st, hst, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hv, bind_ok_eq hst] at hs
    cases st with
    | pending =>
      simp only at h hs
      obtain ⟨s, hsc, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hsc] at hs
      obtain ⟨c', hc', hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      simp only [Inst.healthy] at hh
      exact ARel.blk M _ (sList_vals pend p 0 s c c' hc hc' hh (noFailedL_blk1 M _ _ hf))
    | value w =>
      simp only at h hs
      cases tp <;> simp only at h hs <;> obtain ⟨bs, hbs, h⟩ := E.bind_ok h <;>
      simp only [bind_ok_eq hbs] at hs <;>
      ( obtain ⟨s, hsc, h⟩ := E.bind_ok h
        obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [bind_ok_eq hsc] at hs
        obtain ⟨c', hc', hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        simp only [Inst.healthy] at hh
        exact ARel.blk M _ (sList_vals tb p 0 s c c' hc hc' hh (noFailedL_blk1 M _ _ hf)))
    | rejected w =>
      simp only at h hs
      cases hasCatch
      · simp only [Bool.false_eq_true, ite_false] at h; cases h
      · simp only [ite_true] at h hs
        cases cp <;> simp only at h hs <;> obtain ⟨bs, hbs, h⟩ := E.bind_ok h <;>
        simp only [bind_ok_eq hbs] at hs <;>
        ( obtain ⟨s, hsc, h⟩ := E.bind_ok h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [bind_ok_eq hsc] at hs
          obtain ⟨c', hc', hs⟩ := E.bind_ok hs
          cases E.pure_ok hs
          simp only [Inst.healthy] at hh
          exact ARel.blk M _ (sList_vals cb p 0 s c c' hc hc' hh (noFailedL_blk1 M _ _ hf)))
  | .snippet _ _, p, sc, x, out, h, hs, _, _ => by
    simp only [mNode] at h; cases E.pure_ok h
    simp only [sNode] at hs; cases E.pure_ok hs; exact .nil
  | .constTag _ _, p, sc, x, out, h, hs, _, _ => by
    simp only [mNode] at h; cases E.pure_ok h
    simp only [sNode] at hs; cases E.pure_ok hs; exact .nil
  | .render f args opt, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    simp only [sNode] at hs
    cases hl : sc.lookup f with
    | none =>
      simp only [hl] at h hs
      cases opt
      · simp only [Bool.false_eq_true, ite_false] at h; cases h
      · simp only [ite_true] at h hs; cases E.pure_ok h; cases E.pure_ok hs; exact .nil
    | some b =>
      cases b with
      | val v =>
        simp only [hl] at h hs
        by_cases hc : (opt && S.srv.nullish v) = true
        · simp only [hc, ite_true] at h hs; cases E.pure_ok h; cases E.pure_ok hs; exact .nil
        · simp only [hc, Bool.false_eq_true, ite_false] at h; cases h
      | snip sid clo =>
        simp only [hl] at h hs
        obtain ⟨vs, hvs, h⟩ := E.bind_ok h
        simp only [bind_ok_eq hvs] at hs
        cases hd : P.snip sid with
        | none => simp only [hd] at h; cases h
        | some d =>
          simp only [hd] at h hs
          obtain ⟨s, hsc, h⟩ := E.bind_ok h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [bind_ok_eq hsc] at hs
          obtain ⟨c', hc', hs⟩ := E.bind_ok hs
          cases E.pure_ok hs
          simp only [Inst.healthy] at hh
          exact ARel.blk M _ (HM p s d.body c c' hc hc' hh (noFailedL_blk1 M _ _ hf))
  | .comp name props snips, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨vals, hvals, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hvals] at hs
    cases hd : P.comp name with
    | none => simp only [hd] at h; cases h
    | some d =>
      simp only [hd] at h hs
      obtain ⟨s, hsc, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hsc] at hs
      obtain ⟨c', hc', hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      simp only [Inst.healthy] at hh
      exact ARel.blk M _ (HM p s d.body c c' hc hc' hh (noFailedL_blk1 M _ _ hf))
  | .boundary failed cs, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, hsc, hk⟩ := E.bind_ok hin
      simp only [Inst.healthy, Option.isNone_none, Bool.true_and] at hh
      simp only [sNode] at hs
      split at hs
      · rename_i f hf0
        cases E.pure_ok hs
        simp only [bind_ok_eq hsc] at hf0
        exact ARel.blk M _ (sList_vals cs p 0 s c f hk hf0 hh (noFailedL_blk1 M _ _ hf))
      · split at hs
        · split at hs
          · obtain ⟨e', -, hs⟩ := E.bind_ok hs
            obtain ⟨s', -, hs⟩ := E.bind_ok hs
            obtain ⟨c', -, hs⟩ := E.bind_ok hs
            cases E.pure_ok hs
            rw [noFailedL_failed] at hf
            cases hf
          · cases hs
        · cases hs
      · cases hs
    · split at h
      · split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h
          obtain ⟨c, -, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp [Inst.healthy] at hh
        · cases h
      · cases h
    · cases h
end

end vals

/-- **The server output of any fragment is the client's instance, attribute values included**
    (sec-ssr-construct-output, sec-annex-d-ssr-full-attrs): when the client instantiates a
    fragment, with any attributes, in the context in which the server evaluates it, and the
    server renders it without showing a `failed` snippet, the server output is `srvOfL` of the
    instance, and each element's attributes are those that SerializeAttribute writes for the
    attribute list from which the client computed its attributes, in the same scope
    (`AttrsBy`, sec-attribute-runtime-server, sec-attribute-runtime-client,
    sec-annex-d-ssr-int-attrs). No admissibility is assumed. -/
theorem sRender_vals (P : Prog) (S : SCtx V) (M : Markers) {L : Type} (g : Nat) :
    ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
      (out : List (DNode L)), mount P S.srv g n p sc ns = .ok is →
      sRender P S M n sc ns = .ok out → Inst.healthyL is = true → noFailedL M out = true →
      ARel (AttrsBy S) out (srvOfL M is)
  | 0, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, p, sc, ns, is, out, h, hs, hh, hf => by
    simp only [mount] at h
    obtain ⟨s, hsc, h⟩ := E.bind_ok h
    simp only [sRender, bind_ok_eq hsc] at hs
    exact sList_vals P S M g (mount P S.srv g n) (sRender P S M n)
      (fun p sc ns is out h hs hh hf => sRender_vals P S M g n p sc ns is out h hs hh hf)
      ns p 0 s is out h hs hh hf


/-! ## Parsing the server output, attribute values included -/

/-- **The browser parses the server's HTML of any fragment into the client's DOM, attribute values
    related** (ssr.output.markers, ssr.output.body, attr.server.serialize, sec-annex-d-ssr-int-attrs):
    under the hypotheses of `ssr_parse_all`, the parsed body without markers and the client's DOM
    of `render` are related by `AttrsBy`: the same texts, `{@html}` markup, element names and
    nesting, and each element's parsed attributes and the client's attributes of the element at
    the same position are SerializeAttribute and ApplyAttribute of one attribute list in one
    scope (whose existence the theorem states; see `AttrsBy`). -/
theorem ssr_parse_values (P : Prog) (S : SCtx V) (M : Markers) (g n : Nat) (p : List Nat)
    (sc : Scope V) (ns : List RNode) (is : List (Inst V)) (out : List (DNode Unit))
    (h : mount P S.srv g n p sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ body head ts, ssr P S M n sc ns = .ok (body, head) ∧ render P S.srv n sc ns = .ok ts ∧
      parseHtml body = rootOut M .root (dStripL out) ∧
      ARel (AttrsBy S) (normList (parseHtml body : List (DNode Unit)) : List (DNode Unit))
        (normList (domOfL (Tree.stripL ts))) ∧
      ARel (AttrsBy S) (normList (dHeadL M out) : List (DNode Unit)) (normList (domOfL (headL ts))) := by
  have hv := mount_view P S.srv g n p sc ns
  rw [h] at hv
  have he := mount_eok P S.srv g n p sc ns is h
  have hsh := sRender_vals P S M g n p sc ns is out h hs hh hf
  refine ⟨serList (rootOut M .root (dStripL out)), serList (dHeadL M out), Inst.viewL is, ?_,
    hv.symm, parse_serialize _ hwf, ?_, ?_⟩
  · simp only [ssr, ssrTree, bind_ok_eq hs]
    rfl
  · rw [parse_serialize _ hwf]
    have e : (normList (domOfL (Tree.stripL (Inst.viewL is))) : List (DNode Unit)) =
        normList (rootOut M .root (dStripL (srvOfL M is : List (DNode Unit)))) := by
      rw [normList_rootOut, norm_stripL, srvOfL_norm M is he, ← norm_stripL, strip_domL]
    rw [e]
    exact ARel.norm (ARel.rootOut M .root (ARel.dstrip hsh))
  · have e : (normList (domOfL (headL (Inst.viewL is))) : List (DNode Unit)) =
        normList (dHeadL M (srvOfL M is : List (DNode Unit))) := by
      rw [norm_dHead, srvOfL_norm M is he, ← norm_dHead0, head_dom]
    rw [e]
    exact ARel.norm (ARel.dHead M hsh)

/-! ## One attribute on both sides -/

/-- The attribute list after one attribute of name `k` is applied with the outcome `o`
    (sec-attribute-runtime-server, sec-attribute-runtime-client): a later attribute of the same
    name replaces an earlier one, and `none` removes it (attr.runtime.nullish-removed,
    attr.server.nullish). -/
def updAttr (l : List (String × String)) (k : String) : Option String → List (String × String)
  | some s => l.filter (fun p => p.1 != k) ++ [(k, s)]
  | none => l.filter (fun p => p.1 != k)

theorem lookup_filter_ne (k j : String) (hj : j ≠ k) :
    ∀ (l : List (String × String)), (l.filter (fun p => p.1 != k)).lookup j = l.lookup j
  | [] => rfl
  | (a, b) :: l => by
    rw [List.filter_cons]
    by_cases ha : a = k
    · subst ha
      have h2 : (j == a) = false := by simpa using hj
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, List.lookup, h2]
      exact lookup_filter_ne a j hj l
    · have h1 : (a != k) = true := by simpa using ha
      simp only [h1, ite_true, List.lookup]
      split
      · rfl
      · exact lookup_filter_ne k j hj l

theorem lookup_filter_self (k : String) :
    ∀ (l : List (String × String)), (l.filter (fun p => p.1 != k)).lookup k = none
  | [] => rfl
  | (a, b) :: l => by
    rw [List.filter_cons]
    by_cases ha : a = k
    · subst ha
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact lookup_filter_self a l
    · have h1 : (a != k) = true := by simpa using ha
      have h2 : (k == a) = false := beq_eq_false_iff_ne.mpr (fun e => ha e.symm)
      simp only [h1, ite_true, List.lookup, h2]
      exact lookup_filter_self k l

theorem lookup_append_none {l r : List (String × String)} (k : String) (h : l.lookup k = none) :
    (l ++ r).lookup k = r.lookup k := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · cases h
    · simp only [List.cons_append, List.lookup]; rename_i hk; simp [hk, ih h]

theorem lookup_append_some {l r : List (String × String)} (k : String) (v : String)
    (h : l.lookup k = some v) : (l ++ r).lookup k = some v := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · cases h; rename_i hk; simp [List.lookup, hk]
    · rename_i hk; simp [List.lookup, hk, ih h]

/-- The attribute just applied is the one that a lookup finds (sec-attribute-runtime-server). -/
theorem updAttr_self (l : List (String × String)) (k : String) (o : Option String) :
    (updAttr l k o).lookup k = o := by
  cases o with
  | none => exact lookup_filter_self k l
  | some s =>
    simp only [updAttr]
    rw [lookup_append_none k (lookup_filter_self k l)]
    simp [List.lookup]

/-- An attribute of another name is unchanged (sec-attribute-runtime-server). -/
theorem updAttr_other (l : List (String × String)) (k j : String) (hj : j ≠ k) (o : Option String) :
    (updAttr l k o).lookup j = l.lookup j := by
  cases o with
  | none => exact lookup_filter_ne k j hj l
  | some s =>
    simp only [updAttr]
    cases hl : (l.filter (fun p => p.1 != k)).lookup j with
    | none =>
      rw [lookup_append_none j hl]
      have : (j == k) = false := by simpa using hj
      rw [← lookup_filter_ne k j hj l, hl]
      simp [List.lookup, this]
    | some v =>
      rw [lookup_append_some j v hl, ← hl, lookup_filter_ne k j hj l]

section one
variable (S : SCtx V)

/-- The name under which the server writes an attribute (attr.server.serialize): ASCII-lowercased
    in HTML. -/
def srvName (ns : Ns) (name : String) : String := if isHtml ns then name.toLower else name

/-- The server outcome of one attribute (sec-attribute-runtime-server, sec-serializeattribute):
    EvaluateAttributeValue, the null that replaces an empty String of a boolean attribute covered
    by attr.runtime.boolean, then SerializeAttribute under the server name. -/
def srvAttrVal (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V) (name : String) (v : AVal) :
    R V (Option String) := do
  let w ← attrValue S.srv sc v
  let w := if boolCovered ns tag spread name v && S.string? w == some "" then S.undefined else w
  serializeAttr S (isHtml ns && isBooleanAttr (srvName ns name)) (srvName ns name) w

/-- The client outcome of one attribute in the server's evaluation context
    (sec-attribute-runtime-client, sec-applyattribute): `attrString`, or for an element with a
    spread attribute EvaluateAttributeValue followed by `attrStringV`. -/
def cliAttrVal (spread : Bool) (sc : Scope V) (name : String) (v : AVal) : R V (Option String) :=
  if spread then do
    let w ← attrValue S.srv sc v
    attrStringV S.srv name w
  else attrString S.srv sc name v

/-- A step that is not an attribute leaves the content attributes unchanged
    (sec-attribute-runtime-client): directives, `class`, `style` and event attributes contribute
    other parts of the element's state. -/
theorem attrStep_keeps (C : RCtx V) (spread : Bool) (sc : Scope V) (acc acc' : AttrAcc V) (a : RAttr)
    (ha : ∀ name v, a ≠ .attr name v) (h : attrStep C spread sc acc a = .ok acc') :
    acc'.attrs = acc.attrs := by
  cases a with
  | attr name v => exact absurd rfl (ha name v)
  | event t e =>
    simp only [attrStep] at h
    obtain ⟨w, -, h⟩ := E.bind_ok h
    split at h <;> (cases E.pure_ok h; rfl)
  | classAttr v c =>
    simp only [attrStep] at h
    split at h
    all_goals
      obtain ⟨b, -, h⟩ := E.bind_ok h
      try (obtain ⟨b', -, h⟩ := E.bind_ok h)
      split at h
      all_goals
        obtain ⟨bd, -, h⟩ := E.bind_ok h
        cases E.pure_ok h; rfl
  | styleAttr v =>
    simp only [attrStep] at h
    split at h
    all_goals
      obtain ⟨b, -, h⟩ := E.bind_ok h
      try (obtain ⟨b', -, h⟩ := E.bind_ok h)
      cases E.pure_ok h; rfl
  | classDir n e =>
    simp only [attrStep] at h
    obtain ⟨b, -, h⟩ := E.bind_ok h
    cases E.pure_ok h; rfl
  | styleDir n v imp =>
    simp only [attrStep] at h
    obtain ⟨b, -, h⟩ := E.bind_ok h
    split at h
    · cases E.pure_ok h; rfl
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      cases E.pure_ok h; rfl

theorem srvStep_attrs (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V)
    (acc acc' : AttrAcc V) (a : RAttr) (h : srvStep S ns tag spread sc acc a = .ok acc') :
    (∃ name v o, a = .attr name v ∧ srvAttrVal S ns tag spread sc name v = .ok o ∧
      acc'.attrs = updAttr acc.attrs (srvName ns name) o) ∨
    ((∀ name v, a ≠ .attr name v) ∧ acc'.attrs = acc.attrs) := by
  cases a with
  | attr name v =>
    left
    simp only [srvStep] at h
    obtain ⟨w, hw, h⟩ := E.bind_ok h
    obtain ⟨o, ho, h⟩ := E.bind_ok h
    refine ⟨name, v, o, rfl, ?_, ?_⟩
    · simp only [srvAttrVal, bind_ok_eq hw, srvName]; exact ho
    · cases o <;> cases E.pure_ok h <;> rfl
  | event t e =>
    right; simp only [srvStep] at h; cases E.pure_ok h; exact ⟨(fun _ _ e => RAttr.noConfusion e), rfl⟩
  | classAttr v c => right; exact ⟨(fun _ _ e => RAttr.noConfusion e), attrStep_keeps S.srv spread sc acc acc' _ (fun _ _ e => RAttr.noConfusion e) (by simpa only [srvStep] using h)⟩
  | styleAttr v => right; exact ⟨(fun _ _ e => RAttr.noConfusion e), attrStep_keeps S.srv spread sc acc acc' _ (fun _ _ e => RAttr.noConfusion e) (by simpa only [srvStep] using h)⟩
  | classDir n e => right; exact ⟨(fun _ _ e => RAttr.noConfusion e), attrStep_keeps S.srv spread sc acc acc' _ (fun _ _ e => RAttr.noConfusion e) (by simpa only [srvStep] using h)⟩
  | styleDir n v imp => right; exact ⟨(fun _ _ e => RAttr.noConfusion e), attrStep_keeps S.srv spread sc acc acc' _ (fun _ _ e => RAttr.noConfusion e) (by simpa only [srvStep] using h)⟩

theorem cliStep_attrs (spread : Bool) (sc : Scope V)
    (acc acc' : AttrAcc V) (a : RAttr) (h : attrStep S.srv spread sc acc a = .ok acc') :
    (∃ name v o, a = .attr name v ∧ cliAttrVal S spread sc name v = .ok o ∧
      acc'.attrs = updAttr acc.attrs name o) ∨
    ((∀ name v, a ≠ .attr name v) ∧ acc'.attrs = acc.attrs) := by
  cases a with
  | attr name v =>
    left
    simp only [attrStep] at h
    split at h
    · rename_i hsp
      obtain ⟨w, hw, h⟩ := E.bind_ok h
      obtain ⟨o, ho, h⟩ := E.bind_ok h
      refine ⟨name, v, o, rfl, ?_, ?_⟩
      · simp only [cliAttrVal, hsp, ite_true, bind_ok_eq hw]; exact ho
      · cases o <;> cases E.pure_ok h <;> rfl
    · rename_i hsp
      obtain ⟨o, ho, h⟩ := E.bind_ok h
      refine ⟨name, v, o, rfl, ?_, ?_⟩
      · simp only [cliAttrVal, hsp, Bool.false_eq_true, ite_false]; exact ho
      · cases o <;> cases E.pure_ok h <;> rfl
  | event t e => right; exact ⟨(fun _ _ e => RAttr.noConfusion e), attrStep_keeps S.srv spread sc acc acc' _ (fun _ _ e => RAttr.noConfusion e) h⟩
  | classAttr v c => right; exact ⟨(fun _ _ e => RAttr.noConfusion e), attrStep_keeps S.srv spread sc acc acc' _ (fun _ _ e => RAttr.noConfusion e) h⟩
  | styleAttr v => right; exact ⟨(fun _ _ e => RAttr.noConfusion e), attrStep_keeps S.srv spread sc acc acc' _ (fun _ _ e => RAttr.noConfusion e) h⟩
  | classDir n e => right; exact ⟨(fun _ _ e => RAttr.noConfusion e), attrStep_keeps S.srv spread sc acc acc' _ (fun _ _ e => RAttr.noConfusion e) h⟩
  | styleDir n v imp => right; exact ⟨(fun _ _ e => RAttr.noConfusion e), attrStep_keeps S.srv spread sc acc acc' _ (fun _ _ e => RAttr.noConfusion e) h⟩

/-- Attributes of other server names do not change the attribute `j` on the server
    (sec-attribute-runtime-server). -/
theorem srvFold_other (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V) (j : String) :
    ∀ (as : List RAttr) (acc acc' : AttrAcc V),
      (∀ name v, RAttr.attr name v ∈ as → srvName ns name ≠ j) →
      as.foldlM (srvStep S ns tag spread sc) acc = .ok acc' → acc'.attrs.lookup j = acc.attrs.lookup j
  | [], acc, acc', _, h => by cases h; rfl
  | a :: as, acc, acc', hn, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    rw [srvFold_other ns tag spread sc j as b acc' (fun n v hm => hn n v (List.mem_cons_of_mem _ hm)) h]
    rcases srvStep_attrs S ns tag spread sc acc b a hb with ⟨name, v, o, rfl, -, he⟩ | ⟨-, he⟩
    · rw [he, updAttr_other _ _ _ (Ne.symm (hn name v List.mem_cons_self)) o]
    · rw [he]

/-- Attributes of other names do not change the attribute `j` on the client
    (sec-attribute-runtime-client). -/
theorem cliFold_other (spread : Bool) (sc : Scope V) (j : String) :
    ∀ (as : List RAttr) (acc acc' : AttrAcc V), (∀ name v, RAttr.attr name v ∈ as → name ≠ j) →
      as.foldlM (attrStep S.srv spread sc) acc = .ok acc' → acc'.attrs.lookup j = acc.attrs.lookup j
  | [], acc, acc', _, h => by cases h; rfl
  | a :: as, acc, acc', hn, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    rw [cliFold_other spread sc j as b acc' (fun n v hm => hn n v (List.mem_cons_of_mem _ hm)) h]
    rcases cliStep_attrs S spread sc acc b a hb with ⟨name, v, o, rfl, -, he⟩ | ⟨-, he⟩
    · rw [he, updAttr_other _ _ _ (Ne.symm (hn name v List.mem_cons_self)) o]
    · rw [he]

theorem foldlM_append_ok {α : Type} (f : AttrAcc V → α → R V (AttrAcc V)) (l1 l2 : List α)
    (acc acc' : AttrAcc V) (h : (l1 ++ l2).foldlM f acc = .ok acc') :
    ∃ mid, l1.foldlM f acc = .ok mid ∧ l2.foldlM f mid = .ok acc' := by
  rw [List.foldlM_append] at h
  exact E.bind_ok h

/-- **The server value of an attribute** (attr.server.serialize, sec-serializeattribute): the
    last attribute of a server name `srvName ns name` decides that attribute of the server output:
    its value is SerializeAttribute of the value of EvaluateAttributeValue. -/
theorem srvFold_at (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V)
    (pre post : List RAttr) (name : String) (v : AVal) (acc acc' : AttrAcc V)
    (hpost : ∀ n w, RAttr.attr n w ∈ post → srvName ns n ≠ srvName ns name)
    (h : (pre ++ RAttr.attr name v :: post).foldlM (srvStep S ns tag spread sc) acc = .ok acc') :
    ∃ o, srvAttrVal S ns tag spread sc name v = .ok o ∧ acc'.attrs.lookup (srvName ns name) = o := by
  obtain ⟨m, -, h⟩ := foldlM_append_ok _ pre _ acc acc' h
  simp only [List.foldlM_cons] at h
  obtain ⟨b, hb, h⟩ := E.bind_ok h
  rcases srvStep_attrs S ns tag spread sc m b _ hb with ⟨name', v', o, he, ho, hb'⟩ | ⟨hn, -⟩
  · cases he
    refine ⟨o, ho, ?_⟩
    rw [srvFold_other S ns tag spread sc _ post b acc' hpost h, hb', updAttr_self]
  · exact absurd rfl (hn name v)

/-- **The client value of an attribute** (sec-applyattribute, attr.runtime.static,
    attr.runtime.stringified, attr.runtime.nullish-removed): the last attribute of a name decides
    that attribute of the client's element: ApplyAttribute of the value of
    EvaluateAttributeValue. -/
theorem cliFold_at (spread : Bool) (sc : Scope V)
    (pre post : List RAttr) (name : String) (v : AVal) (acc acc' : AttrAcc V)
    (hpost : ∀ n w, RAttr.attr n w ∈ post → n ≠ name)
    (h : (pre ++ RAttr.attr name v :: post).foldlM (attrStep S.srv spread sc) acc = .ok acc') :
    ∃ o, cliAttrVal S spread sc name v = .ok o ∧ acc'.attrs.lookup name = o := by
  obtain ⟨m, -, h⟩ := foldlM_append_ok _ pre _ acc acc' h
  simp only [List.foldlM_cons] at h
  obtain ⟨b, hb, h⟩ := E.bind_ok h
  rcases cliStep_attrs S spread sc m b _ hb with ⟨name', v', o, he, ho, hb'⟩ | ⟨hn, -⟩
  · cases he
    refine ⟨o, ho, ?_⟩
    rw [cliFold_other S spread sc _ post b acc' hpost h, hb', updAttr_self]
  · exact absurd rfl (hn name v)

theorem attrLookup_append_none (k : Str) :
    ∀ (l r : List (Str × Str)), attrLookup k r = none → attrLookup k (l ++ r) = attrLookup k l
  | [], r, h => by simpa [attrLookup] using h
  | (a, b) :: l, r, h => by
    simp only [List.cons_append, attrLookup]
    split
    · rfl
    · exact attrLookup_append_none k l r h

theorem attrLookup_single_ne (k a v : Str) (h : a ≠ k) : attrLookup k [(a, v)] = none := by
  simp only [attrLookup, h, ite_false]

theorem attrLookup_map (k : String) :
    ∀ (l : List (String × String)),
      attrLookup k.toList (l.map (fun p => (p.1.toList, p.2.toList))) = (l.lookup k).map String.toList
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, attrLookup, List.lookup]
    by_cases hk : a = k
    · subst hk
      simp
    · have h1 : a.toList ≠ k.toList := fun e => hk (String.toList_inj.mp e)
      have h2 : (k == a) = false := beq_eq_false_iff_ne.mpr (fun e => hk e.symm)
      simp only [h1, ite_false, h2]
      exact attrLookup_map k l

/-- The attributes of `dAttrs` other than `class` and `style` are the content attributes
    (sec-annex-d-ssr-render). -/
theorem dAttrs_lookup (d : EData V) (k : String) (hc : k ≠ "class") (hs : k ≠ "style") :
    attrLookup k.toList (dAttrs d) = (d.attrs.lookup k).map String.toList := by
  have e1 : "class".toList ≠ k.toList := fun e => hc (String.toList_inj.mp e).symm
  have e2 : "style".toList ≠ k.toList := fun e => hs (String.toList_inj.mp e).symm
  obtain ⟨as, cl, st, ls⟩ := d
  have key : ∀ (B C : List (Str × Str)), attrLookup k.toList B = none →
      attrLookup k.toList C = none →
      attrLookup k.toList (as.map (fun p => (p.1.toList, p.2.toList)) ++ B ++ C) =
        (as.lookup k).map String.toList := by
    intro B C hB hC
    rw [attrLookup_append_none _ _ _ hC, attrLookup_append_none _ _ _ hB, attrLookup_map]
  simp only [dAttrs]
  apply key
  · rcases cl with _ | toks
    · rfl
    · exact attrLookup_single_ne _ _ _ e1
  · rcases st with _ | ds
    · rfl
    · dsimp only
      split
      · rfl
      · exact attrLookup_single_ne _ _ _ e2

/-- **One attribute, read off both sides of `AttrsBy`** (attr.server.serialize,
    sec-applyattribute, sec-annex-d-ssr-int-attrs): for an element without a spread attribute
    whose last attribute named `k` (a lowercase name other than `class` and `style`) is
    `k = v`, the server value of `k` (after parsing, by `ssr_parse_values`) is the outcome of
    SerializeAttribute and the client value is the outcome of ApplyAttribute, both of the same
    EvaluateAttributeValue in the same scope. -/
theorem attrsBy_value (ns : Ns) (tag : String) (sc : Scope V) (pre post : List RAttr) (k : String)
    (v : AVal) (d d' : EData V) (hk : k.toLower = k) (hc : k ≠ "class") (hs : k ≠ "style")
    (hpost : ∀ n w, RAttr.attr n w ∈ post → n.toLower ≠ k ∧ n ≠ k)
    (hd : attrsOf S.srv false sc (pre ++ RAttr.attr k v :: post) = .ok d)
    (hd' : srvData S ns tag false sc (pre ++ RAttr.attr k v :: post) = .ok d') :
    ∃ os oc, srvAttrVal S ns tag false sc k v = .ok os ∧ attrString S.srv sc k v = .ok oc ∧
      attrLookup k.toList (dAttrs d') = os.map String.toList ∧
      attrLookup k.toList (dAttrs d) = oc.map String.toList := by
  simp only [attrsOf] at hd
  obtain ⟨acc, hacc, hd⟩ := E.bind_ok hd
  cases E.pure_ok hd
  simp only [srvData] at hd'
  obtain ⟨acc', hacc', hd'⟩ := E.bind_ok hd'
  cases E.pure_ok hd'
  have hsn : srvName ns k = k := by simp [srvName, hk]
  obtain ⟨os, hos, hl⟩ := srvFold_at S ns tag false sc pre post k v {} acc'
    (fun n w hm => by
      rw [hsn]; have := hpost n w hm
      simp only [srvName]; split
      · exact this.1
      · exact this.2) hacc'
  obtain ⟨oc, hoc, hl'⟩ := cliFold_at S false sc pre post k v {} acc
    (fun n w hm => (hpost n w hm).2) hacc
  rw [hsn] at hl
  refine ⟨os, oc, hos, by simpa [cliAttrVal] using hoc, ?_, ?_⟩
  · rw [dAttrs_lookup _ k hc hs]; simp [hl]
  · rw [dAttrs_lookup _ k hc hs]; simp [hl']

/-- **A String value: the parsed value is the client value** (attr.server.serialize,
    attr.runtime.stringified, sec-annex-d-ssr-int-attrs): for an attribute `k={e}` whose value is
    a String `s`, of a name that is not a boolean attribute name, `hidden` or `translate` and does
    not start with `bind:`, both sides hold `s`. -/
theorem attrsBy_string (hL : S.Lawful) (ns : Ns) (tag : String) (sc : Scope V) (k : String)
    (e : Js) (w : V) (s : String) (he : S.srv.eval sc e = .ok w) (hstr : S.string? w = some s)
    (hn : S.nullish w = false) (hb : isBooleanAttr k = false) (hh : k ≠ "hidden")
    (ht : k ≠ "translate") (hbind : k.startsWith "bind:" = false) (hk : k.toLower = k) :
    srvAttrVal S ns tag false sc k (.expr e) = .ok (some s) ∧
      attrString S.srv sc k (.expr e) = .ok (some s) := by
  have hsn : srvName ns k = k := by simp [srvName, hk]
  have hbc : boolCovered ns tag false k (.expr e) = false := by simp [boolCovered, hb]
  constructor
  · simp only [srvAttrVal, attrValue, bind_ok_eq he, hbc, Bool.false_and, Bool.false_eq_true,
      ite_false, hsn, hb, Bool.and_false, serializeAttr]
    have h1 : (k == "hidden") = false := by simpa using hh
    have h2 : (k == "translate") = false := by simpa using ht
    simp only [h1, Bool.false_and, hn, Bool.false_eq_true, ite_false, h2]
    rw [hL.text_string w s hstr]; rfl
  · simp only [attrString, bind_ok_eq he, attrStringV, hbind, Bool.false_eq_true, ite_false]
    show (if S.srv.nullish w = true then _ else _) = _
    have : S.srv.nullish w = false := hn
    simp only [this, Bool.false_eq_true, ite_false]
    have : S.srv.string? w = some s := hstr
    simp [this]; rfl

/-- **A nullish value: absent on both sides** (attr.server.nullish, attr.runtime.nullish-removed,
    sec-annex-d-ssr-int-attrs): for `k={e}` whose value is undefined or null, of a name that does
    not start with `bind:`, neither the server nor the client has the attribute. -/
theorem attrsBy_nullish (ns : Ns) (tag : String) (sc : Scope V) (k : String) (e : Js) (w : V)
    (he : S.srv.eval sc e = .ok w) (hn : S.nullish w = true) (hu : S.nullish S.undefined = true)
    (hbind : k.startsWith "bind:" = false) :
    srvAttrVal S ns tag false sc k (.expr e) = .ok none ∧
      attrString S.srv sc k (.expr e) = .ok none := by
  constructor
  · simp only [srvAttrVal, attrValue, bind_ok_eq he]
    split <;> simp [serializeAttr, hn, hu] <;> rfl
  · simp only [attrString, bind_ok_eq he, attrStringV, hbind, Bool.false_eq_true, ite_false]
    have : S.srv.nullish w = true := hn
    simp [this]; rfl

/-- **A boolean attribute with a truthy value** (attr.server.boolean, sec-annex-d-ssr-int-attrs):
    on an HTML element, `k={e}` with a boolean attribute name `k` and a truthy value that is not
    nullish is written with the empty String, whatever the value; the client's `attrString` holds
    the String of the value (the client model's simplification of attr.runtime.boolean,
    sec-annex-d-ssr-full-not-proved). -/
theorem attrsBy_boolean_truthy (tag : String) (sc : Scope V) (k : String) (e : Js) (w : V)
    (he : S.srv.eval sc e = .ok w) (hn : S.nullish w = false) (htr : S.truthy w = true)
    (hb : isBooleanAttr k = true) (hk : k.toLower = k) (hstr : S.string? w ≠ some "") :
    srvAttrVal S .html tag false sc k (.expr e) = .ok (some "") := by
  have hsn : srvName .html k = k := by simp [srvName, isHtml, hk]
  simp only [srvAttrVal, attrValue, bind_ok_eq he, hsn]
  have : (S.string? w == some "") = false := by simpa using hstr
  simp only [this, Bool.and_false, Bool.false_eq_true, ite_false]
  simp [serializeAttr, isHtml, hb, hn, htr]; rfl

end one

end SvelteSSR
