/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: nested `style` elements in the server output
  (css.nested-style.server, markup.element.server-raw).

  `server_shows`: the `style` elements of the body and of the head of the server output have the contents that
  `ShowsF` gives. `server_written`: the HTML text has each of them as `<style ...>`, the raw text of the source and
  `</style>`, in this order. `server_place`: without markers the output is the DOM of the client, so each element
  is at its position.
-/
import SvelteStyle.Pkg17Styling12Shows
import SvelteSSR.ServerProofs

namespace SvelteStyle.Pkg17Styling12

open SvelteCore SvelteRender SvelteSSR

variable {V L L' : Type}

/-- The tag name `style`. -/
def styleName : Str := ['s', 't', 'y', 'l', 'e']

mutual
/-- The contents of the `style` elements of a node of the server output, in order (css.nested-style.server). -/
def dSheets : DNode L → List Str
  | .element _ n _ _ cs => (if n = styleName then [rawText cs] else []) ++ dSheetsL cs
  | _ => []
/-- `dSheets` for a list of nodes. -/
def dSheetsL : List (DNode L) → List Str
  | [] => []
  | t :: ts => dSheets t ++ dSheetsL ts
end

theorem dSheetsL_append (a b : List (DNode L)) : dSheetsL (a ++ b) = dSheetsL a ++ dSheetsL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [dSheetsL, ih]

theorem rawText_append (a b : List (DNode L)) : rawText (a ++ b) = rawText a ++ rawText b := by
  induction a with
  | nil => rfl
  | cons t a ih => cases t <;> simp [rawText, ih]

theorem rawText_norm : ∀ ts : List (DNode L), rawText (normList ts : List (DNode L')) = rawText ts
  | [] => rfl
  | t :: ts => by
    simp only [normList]
    rw [rawText_append, rawText_norm ts]
    cases t with
    | text d => cases d <;> simp [normNode, rawText]
    | _ => simp [normNode, rawText]

mutual
theorem dSheets_norm : ∀ t : DNode L, dSheetsL (normNode t : List (DNode L')) = dSheets t
  | .text d => by cases d <;> simp [normNode, dSheetsL, dSheets]
  | .comment _ => rfl
  | .raw _ => rfl
  | .element ns n as ls cs => by
    simp only [normNode, dSheetsL, dSheets, rawText_norm, dSheetsL_norm cs, List.append_nil]
/-- Markers, empty text nodes and listeners have no `style` element (sec-hydration-markers). -/
theorem dSheetsL_norm : ∀ ts : List (DNode L), dSheetsL (normList ts : List (DNode L')) = dSheetsL ts
  | [] => rfl
  | t :: ts => by simp only [normList, dSheetsL, dSheetsL_append, dSheets_norm t, dSheetsL_norm ts]
end

theorem rawText_dom : ∀ ts : List (Tree V), rawText (domOfL ts) = (childText ts).toList
  | [] => rfl
  | t :: ts => by
    simp only [domOfL, rawText_append, rawText_dom ts]
    cases t with
    | text s => simp [domOf, rawText, childText]
    | raw s => simp only [domOf, childText]; split <;> rfl
    | elem => rfl

theorem name_style (t : String) : t.toList = styleName ↔ t = "style" := by
  rw [show styleName = "style".toList from rfl, String.toList_inj]

mutual
theorem dSheets_dom : ∀ t : Tree V, dSheetsL (domOf t) = (sheets t).map String.toList
  | .text _ => rfl
  | .raw s => by simp only [domOf]; split <;> rfl
  | .elem ns t d cs => by
    simp only [domOf, dSheetsL, dSheets, sheets, rawText_dom, dSheetsL_dom cs, List.append_nil, List.map_append,
      name_style]
    split <;> rfl
theorem dSheetsL_dom : ∀ ts : List (Tree V), dSheetsL (domOfL ts) = (sheetsL ts).map String.toList
  | [] => rfl
  | t :: ts => by simp only [domOfL, sheetsL, dSheetsL_append, dSheets_dom t, dSheetsL_dom ts, List.map_append]
end

section
variable {P : Prog} (S : SCtx V) (hL : S.Lawful) (hA : progAdm P) (M : Markers)
include hL hA

/-- **css.nested-style.server**, position and contents: server rendering of a component succeeds whenever the
    client instantiates it in the server context, and
    - without markers, empty text nodes and listeners, its body is the DOM of the client and its head the content
      of the `svelte:head` elements (so each `style` element is at its position, `ssr_render`);
    - the `style` elements of the head and of the body have, in order, the raw texts of the source that `ShowsF`
      gives, unchanged. -/
theorem server_shows {cs : List (String × Decl)} (h : lowProg cs = .ok P) (fuel : Nat) {name : String} {d : CompDef}
    {decl : Decl} (hd : P.comp name = some d) (hc : declOf cs name = some decl) (sc : Scope V)
    {is : List (Inst V)} (hm : mount P S.srv 0 fuel [] sc d.body = .ok is) :
    ∃ (body head : List (DNode L)) (ts : List (Tree V)) (hs bs : List String),
      ssrTree P S M fuel sc d.body = .ok (body, head) ∧ render P S.srv fuel sc d.body = .ok ts ∧
      (normList body : List (DNode L')) = normList (domOfL (Tree.stripL ts)) ∧
      (normList head : List (DNode L')) = normList (domOfL (headL ts)) ∧
      ShowsF S.srv (declOf cs) sc decl.2 hs bs ∧
      dSheetsL head = hs.map String.toList ∧ dSheetsL body = bs.map String.toList := by
  have hP : ∀ name d, P.comp name = some d → plainPL P d.body = true := fun _ _ hd => (lowProg_comp h hd).1
  obtain ⟨ts, h1, h2, h3, h4⟩ := ssr_render (L := L) (L' := L') P S hL hA M 0 fuel [] sc d.body is hm
    (hA.2 _ _ hd) (mount_healthy hP 0 fuel [] sc d.body is (hP _ _ hd) hm)
  refine ⟨_, _, ts, inHead ts, inBody ts, h2, h1, h3, h4, render_shows h fuel hd hc h1, ?_, ?_⟩
  · rw [← dSheetsL_norm (L' := L'), h4, dSheetsL_norm, dSheetsL_dom]; rfl
  · rw [← dSheetsL_norm (L' := L'), h3, dSheetsL_norm, dSheetsL_dom]; rfl

end

/-! ## The HTML text -/

/-- `Written s cs`: the text `s` has, in order, for each content in `cs` a `style` element that is written as its
    start tag, the content verbatim and its end tag (css.nested-style.server, markup.element.server-raw), with
    other text around them. -/
inductive Written : Str → List Str → Prop
  | nil : Written [] []
  | other (s : Str) {t : Str} {cs : List Str} : Written t cs → Written (s ++ t) cs
  | style (as : List (Str × Str)) (c : Str) {t : Str} {cs : List Str} : Written t cs →
      Written ('<' :: styleName ++ serAttrs as ++ ['>'] ++ c ++ '<' :: '/' :: styleName ++ ['>'] ++ t) (c :: cs)

theorem Written.append {s t : Str} {cs ds : List Str} (h1 : Written s cs) (h2 : Written t ds) :
    Written (s ++ t) (cs ++ ds) := by
  induction h1 with
  | nil => exact h2
  | other s _ ih => rw [List.append_assoc]; exact .other s ih
  | style as c _ ih =>
    have := Written.style as c ih
    simpa [List.append_assoc] using this

theorem Written.plain (s : Str) : Written s [] := by simpa using Written.other s .nil

mutual
/-- Every `style` element of the tree is an HTML element with text only: what the HTML serialization can write
    verbatim (sec-raw-text-elements). A `style` element in SVG or MathML is not a raw text element for HTML
    (sec-annex-f-raw-text-foreign), and a void element has no content. -/
def plainStyles : DNode L → Bool
  | .element ns n _ _ cs => if n = styleName then (match ns with | .html => true | _ => false) && (dSheetsL cs).isEmpty
      else (!(voidIn ns n || rawIn ns n) || (dSheetsL cs).isEmpty) && plainStylesL cs
  | _ => true
/-- `plainStyles` for a list of nodes. -/
def plainStylesL : List (DNode L) → Bool
  | [] => true
  | t :: ts => plainStyles t && plainStylesL ts
end

mutual
theorem written_node : ∀ t : DNode L, plainStyles t = true → Written (serNode t) (dSheets t)
  | .text _, _ => .plain _
  | .comment _, _ => .plain _
  | .raw _, _ => .plain _
  | .element ns n as ls cs, h => by
    simp only [plainStyles] at h
    simp only [dSheets]
    split at h
    · rename_i hn
      rw [Bool.and_eq_true, List.isEmpty_iff] at h
      subst hn
      cases ns with
      | html =>
        rw [h.2, ite_eq_left rfl]
        have h1 : voidIn .html styleName = false := by decide
        have h2 : rawIn .html styleName = true := by decide
        have := Written.style as (rawText cs) .nil
        simpa [serNode, h1, h2, List.append_assoc] using this
      | _ => simp at h
    · rename_i hn
      rw [ite_eq_right hn, List.nil_append]
      rw [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
      rcases h.1 with h1 | h1
      · simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h1
        have := Written.other ('<' :: n ++ serAttrs as ++ ['>'] ++ preLF ns n cs)
          ((written_list cs h.2).append (.plain ('<' :: '/' :: n ++ ['>'])))
        simpa [serNode, h1.1, h1.2, List.append_assoc] using this
      · rw [h1]; exact .plain _
/-- The HTML text of a list of nodes writes each `style` element verbatim (css.nested-style.server). -/
theorem written_list : ∀ ts : List (DNode L), plainStylesL ts = true → Written (serList ts) (dSheetsL ts)
  | [], _ => .nil
  | t :: ts, h => by
    simp only [plainStylesL, Bool.and_eq_true] at h
    exact (written_node t h.1).append (written_list ts h.2)
end

/-- **css.nested-style.server**, the output text: the head and the body of the server output have the `style`
    elements that `ShowsF` gives, each written as its start tag, the raw text of the source verbatim (no
    escaping, no trimming, `{` included) and its end tag. -/
theorem server_written {P : Prog} (S : SCtx V) (hL : S.Lawful) (hA : progAdm P) (M : Markers)
    {cs : List (String × Decl)} (h : lowProg cs = .ok P) (fuel : Nat) {name : String} {d : CompDef}
    {decl : Decl} (hd : P.comp name = some d) (hc : declOf cs name = some decl) (sc : Scope V)
    {is : List (Inst V)} (hm : mount P S.srv 0 fuel [] sc d.body = .ok is) :
    ∃ (body head : List (DNode Unit)) (hs bs : List String),
      ssrTree P S M fuel sc d.body = .ok (body, head) ∧ ssr P S M fuel sc d.body = .ok (serList body, serList head) ∧
      ShowsF S.srv (declOf cs) sc decl.2 hs bs ∧
      (plainStylesL head = true → Written (serList head) (hs.map String.toList)) ∧
      (plainStylesL body = true → Written (serList body) (bs.map String.toList)) := by
  obtain ⟨body, head, ts, hs, bs, h1, _, _, _, h2, h3, h4⟩ :=
    server_shows (L := Unit) (L' := Unit) S hL hA M h fuel hd hc sc hm
  refine ⟨body, head, hs, bs, h1, ?_, h2, fun hp => h3 ▸ written_list head hp, fun hp => h4 ▸ written_list body hp⟩
  unfold ssr; rw [h1]; rfl

end SvelteStyle.Pkg17Styling12
