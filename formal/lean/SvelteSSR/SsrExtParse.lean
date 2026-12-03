/-
  Annex D.7 (SvelteSSR): parsing the server output of any fragment, without the admissibility
  hypothesis of `ssr_parse` (sec-annex-d-ssr-ext-parse).

  `ssr_parse` (`ServerProofs.lean`) assumes `tadmList`: attributes whose serialization by
  SerializeAttribute is the attribute that the client sets. `ssr_parse_all` drops it: for any
  fragment, with boolean attributes, `hidden`, `translate`, attributes without a value, names with
  uppercase letters and two-way bindings, the parser gives back exactly the server output (so the
  attributes are those that SerializeAttribute wrote, as `serializeAttr_*` and `srvStep_name`
  characterize them), and that output is, without markers, the client's DOM of `render` up to
  the attributes of its elements: the same texts, `{@html}` markup, element namespaces and names,
  and nesting (ssr.output.markers, ssr.output.body).
  See spec/93-annex-d-formal/07-ssr.md (sec-annex-d-ssr-ext-parse).
-/
import SvelteSSR.FullAttrs

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-- Normalization (removing comments, empty texts and listeners) keeps the relation of two DOMs
    of the same shape (sec-annex-d-ssr-ext-parse). -/
theorem ARel.norm {L L' : Type} {R : Str → List (Str × Str) → List (Str × Str) → Prop}
    {xs ys : List (DNode L)} (h : ARel R xs ys) :
    ARel R (normList xs : List (DNode L')) (normList ys) := by
  induction h with
  | nil => exact .nil
  | @text d _ _ _ ih =>
    by_cases hd : d.isEmpty = true
    · simpa [normList, normNode, hd] using ih
    · simpa [normList, normNode, hd] using ARel.text ih
  | comment _ ih => simpa [normList, normNode] using ih
  | raw _ ih => simpa [normList, normNode] using ARel.raw ih
  | elem hr _ _ ihc ih => simpa [normList, normNode] using ARel.elem hr ihc ih

theorem ARel.rootOut {L : Type} {R : Str → List (Str × Str) → List (Str × Str) → Prop}
    (M : Markers) (b : Branch) {xs ys : List (DNode L)} (h : ARel R xs ys) :
    ARel R (rootOut M b xs) (rootOut M b ys) := by
  simp only [SvelteSSR.rootOut]
  exact .comment (ARel.append h (.comment .nil))

/-- **The browser parses the server's HTML of any fragment** (ssr.output.markers, ssr.output.body,
    attr.server.serialize; sec-annex-d-ssr-ext-parse): when the client instantiates a fragment,
    with any attributes, in the server's context, the server renders it without showing a
    `failed` snippet, and the server output is serializable, then `render` gives a DOM, the HTML
    parser of the model gives back exactly the server's `body` nodes, and these nodes, without
    markers and empty texts, have the shape of the client's DOM of `render` (`ARel AnyAttrs`); the
    head nodes likewise have the shape of the content of `svelte:head`. No admissibility is
    assumed; the attributes are those that SerializeAttribute writes. -/
theorem ssr_parse_all (P : Prog) (S : SCtx V) (M : Markers) (g n : Nat) (p : List Nat)
    (sc : Scope V) (ns : List RNode) (is : List (Inst V)) (out : List (DNode Unit))
    (h : mount P S.srv g n p sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ body head ts, ssr P S M n sc ns = .ok (body, head) ∧ render P S.srv n sc ns = .ok ts ∧
      parseHtml body = rootOut M .root (dStripL out) ∧
      ARel AnyAttrs (normList (parseHtml body : List (DNode Unit)) : List (DNode Unit))
        (normList (domOfL (Tree.stripL ts))) ∧
      ARel AnyAttrs (normList (dHeadL M out) : List (DNode Unit)) (normList (domOfL (headL ts))) := by
  have hv := mount_view P S.srv g n p sc ns
  rw [h] at hv
  have he := mount_eok P S.srv g n p sc ns is h
  have hsh := sRender_shape P S M g n p sc ns is out h hs hh hf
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

end SvelteSSR
