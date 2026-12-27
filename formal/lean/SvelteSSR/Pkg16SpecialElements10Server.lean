/-
  Annex D.7 (SvelteSSR), package 16-special-elements-10: theorems about the server output of `Pkg16SpecialElements10.lean`.

  * `Law`, `dRender_law`: a property of the output, inside any open elements, that holds for the leaves, is kept
    by concatenation and by elements, holds for every successful rendering of every program;
  * `reports_tree`, `reports_iff`: the reports are the violations among the elements of the output tree
    (svelte-element.server.placement-dev);
  * `names_valid`: every element of the output has a tag of the template or a valid name
    (svelte-element.server.invalid-tag);
  * `dynamic_bad`, `dynamic_ok`, `dynamic_out`, `dynamic_text`: the output of one `svelte:element`
    (svelte-element.server, svelte-element.server.invalid-tag, svelte-element.void);
  * `dRender_plain`: without `svelte:element`, the output is that of `sRender`.
-/
import SvelteSSR.Pkg16SpecialElements10

namespace SvelteSSR.Pkg16SpecialElements10

open SvelteCore SvelteRender SvelteSSR
open SvelteStatic (isValidChild isValidDescendant)
open SvelteStatic.Unified (dashedName)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} {L : Type}

/-! ## The regular elements of a template -/

mutual
/-- Every regular element of the node has a tag that `G` accepts. -/
def tagsN (G : String → Bool) : RNode → Bool
  | .element _ t _ cs => G t && tagsL G cs
  | .dynamic _ _ _ cs => tagsL G cs
  | .ifb _ c a => tagsL G c && tagsL G a
  | .each _ _ _ _ b f => tagsL G b && tagsL G f
  | .key _ b => tagsL G b
  | .await _ p _ t _ c _ => tagsL G p && tagsL G t && tagsL G c
  | .boundary _ cs => tagsL G cs
  | _ => true
/-- `tagsN` of each node. -/
def tagsL (G : String → Bool) : List RNode → Bool
  | [] => true
  | n :: ns => tagsN G n && tagsL G ns
end

/-- `tagsL` of the bodies of the snippets and components of a program. -/
def tagsP (G : String → Bool) (P : Prog) : Prop :=
  (∀ sid d, P.snip sid = some d → tagsL G d.body = true) ∧ (∀ name d, P.comp name = some d → tagsL G d.body = true)

mutual
theorem tagsN_true : ∀ n : RNode, tagsN (fun _ => true) n = true
  | .element _ _ _ cs => by simp [tagsN, tagsL_true cs]
  | .dynamic _ _ _ cs => by simp [tagsN, tagsL_true cs]
  | .ifb _ c a => by simp [tagsN, tagsL_true c, tagsL_true a]
  | .each _ _ _ _ b f => by simp [tagsN, tagsL_true b, tagsL_true f]
  | .key _ b => by simp [tagsN, tagsL_true b]
  | .await _ p _ t _ c _ => by simp [tagsN, tagsL_true p, tagsL_true t, tagsL_true c]
  | .boundary _ cs => by simp [tagsN, tagsL_true cs]
  | .text _ | .html _ | .snippet _ _ | .constTag _ _ | .render _ _ _ | .comp _ _ _ => rfl
theorem tagsL_true : ∀ ns : List RNode, tagsL (fun _ => true) ns = true
  | [] => rfl
  | n :: ns => by simp [tagsL, tagsN_true n, tagsL_true ns]
end

theorem tagsP_true (P : Prog) : tagsP (fun _ => true) P := ⟨fun _ _ _ => tagsL_true _, fun _ _ _ => tagsL_true _⟩

/-! ## Properties of every output -/

/-- A property of the output of a fragment inside the open elements `op` that the constructs of a template keep:
    the elements are regular ones with a tag that `G` accepts, and those of a `svelte:element`, whose name passed
    the check and which has no content if it is void. -/
structure Law (dev : Bool) (G : String → Bool) (Q : List String → List (DNode L) → List Rep → Prop) : Prop where
  nil : ∀ op, Q op [] []
  leaf : ∀ op x, (∀ ns n as ls cs, x ≠ .element ns n as ls cs) → Q op [x] []
  app : ∀ op a b r s, Q op a r → Q op b s → Q op (a ++ b) (r ++ s)
  regular : ∀ op ns t as k r, G t = true → Q (enter t op) k r →
    Q op [.element ns t.toList as [] k] (opened dev t op ++ r)
  dynamic : ∀ op ns t as k r, dashedName t.toList = true → (isVoid t.toList = true → k = [] ∧ r = []) →
    Q (enter t op) k r → Q op [.element ns t.toList as [] k] (opened dev t op ++ r)

namespace Law
variable {dev : Bool} {G : String → Bool} {Q : List String → List (DNode L) → List Rep → Prop} (H : Law dev G Q)
include H

theorem comment (op : List String) (m : Str) : Q op [.comment m] [] := H.leaf op _ (by simp)

theorem root (M : Markers) (b : Branch) {op : List String} {c : List (DNode L)} {r : List Rep} (h : Q op c r) :
    Q op (rootOut M b c) r := by
  have := H.app op _ _ _ _ (H.app op _ _ _ _ (H.comment op (M.opening b)) h) (H.comment op M.close)
  simpa [rootOut] using this

theorem blk (M : Markers) (b : Branch) {op : List String} {c : List (DNode L)} {r : List Rep} (h : Q op c r) :
    Q op (blk1 M b c) r := by
  have := H.app op _ _ _ _ (H.app op _ _ _ _ (H.app op _ _ _ _ (H.comment op (M.opening b)) h)
    (H.comment op M.sep)) (H.comment op M.close)
  simpa [blk1] using this

theorem items (M : Markers) {op : List String} : ∀ ps : List (Out L), (∀ p ∈ ps, Q op p.1 p.2) →
    Q op (itemsOut M (ps.map (·.1))) (ps.map (·.2)).flatten
  | [], _ => H.nil op
  | p :: ps, h => by
    have := H.app op _ _ _ _ (H.app op _ _ _ _ (h p (by simp)) (H.comment op M.sep))
      (Law.items M ps fun q hq => h q (by simp [hq]))
    simpa [itemsOut] using this

end Law

section law
variable (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool)
  (call : List String → Scope V → List RNode → R V (Out L))
  {G : String → Bool} {Q : List String → List (DNode L) → List Rep → Prop} (H : Law dev G Q) (hP : tagsP G P)
  (HC : ∀ op sc ns xs, tagsL G ns = true → call op sc ns = .ok xs → Q op xs.1 xs.2)
include H hP HC

mutual
theorem dList_law : ∀ (ns : List RNode) (op : List String) (sc : Scope V) (xs : Out L), tagsL G ns = true →
    dList P D M dev call op sc ns = .ok xs → Q op xs.1 xs.2
  | [], op, sc, xs, _, h => by cases h; exact H.nil op
  | n :: ns, op, sc, xs, hg, h => by
    simp only [tagsL, Bool.and_eq_true] at hg
    simp only [dList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact H.app op _ _ _ _ (dNode_law n op sc a hg.1 ha) (dList_law ns op sc b hg.2 hb)

theorem dNode_law : ∀ (n : RNode) (op : List String) (sc : Scope V) (xs : Out L), tagsN G n = true →
    dNode P D M dev call op sc n = .ok xs → Q op xs.1 xs.2
  | .text parts, op, sc, xs, _, h => by
    simp only [dNode] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    cases E.pure_ok h
    dsimp only
    split
    · exact H.nil op
    · exact H.leaf op _ (by simp)
  | .html e, op, sc, xs, _, h => by
    simp only [dNode] at h
    peel h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    cases E.pure_ok h
    refine H.blk M _ ?_
    split
    · exact H.nil op
    · exact H.leaf op _ (by simp)
  | .element ns tag as cs, op, sc, xs, hg, h => by
    simp only [tagsN, Bool.and_eq_true] at hg
    simp only [dNode] at h
    peel h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact H.regular op ns tag _ _ _ hg.1 (dList_law cs _ s k hg.2 hk)
  | .dynamic ns te as cs, op, sc, xs, hg, h => by
    simp only [tagsN] at hg
    simp only [dNode] at h
    peel h
    split at h
    · obtain ⟨t, -, h⟩ := E.bind_ok h
      split at h
      · rename_i hn
        peel h
        split at h
        · cases h
          exact H.blk M _ (H.dynamic op _ t _ _ _ hn (fun _ => ⟨rfl, rfl⟩) (H.nil _))
        · rename_i hv
          obtain ⟨s, -, h⟩ := E.bind_ok h
          obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          refine H.blk M _ ?_
          exact H.dynamic op _ t _ _ _ hn (fun hv' => absurd hv' hv) (dList_law cs _ s k hg hk)
      · cases h
    · cases E.pure_ok h; exact H.blk M _ (H.nil op)
  | .ifb t c a, op, sc, xs, hg, h => by
    simp only [tagsN, Bool.and_eq_true] at hg
    simp only [dNode] at h
    peel h
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact H.blk M _ (dList_law c op s k hg.1 hk)
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact H.blk M _ (dList_law a op s k hg.2 hk)
  | .each coll ctx idx key body fb, op, sc, xs, hg, h => by
    simp only [tagsN, Bool.and_eq_true] at hg
    simp only [dNode] at h
    peel h; peel h; peel h
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact H.blk M _ (dList_law fb op s k hg.2 hk)
    · obtain ⟨ps, hps, h⟩ := E.bind_ok h
      cases E.pure_ok h
      refine H.root M _ (H.items M ps fun p hp => ?_)
      obtain ⟨s0, -, hf⟩ := Pkg19CustomElements08.mapR_from hps p hp
      obtain ⟨s, -, hf⟩ := E.bind_ok hf
      exact dList_law body op s p hg.1 hf
  | .key e body, op, sc, xs, hg, h => by
    simp only [tagsN] at hg
    simp only [dNode] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact H.blk M _ (dList_law body op s k hg hk)
  | .await e pend tp tb cp cb hasCatch, op, sc, xs, hg, h => by
    simp only [tagsN, Bool.and_eq_true] at hg
    simp only [dNode] at h
    peel h
    obtain ⟨st, -, h⟩ := E.bind_ok h
    cases st with
    | pending =>
      simp only at h
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact H.blk M _ (dList_law pend op s k hg.1.1 hk)
    | value w =>
      simp only at h
      cases tp <;>
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact H.blk M _ (dList_law tb op s k hg.1.2 hk)
    | rejected w =>
      simp only at h
      split at h
      · cases cp <;>
        · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact H.blk M _ (dList_law cb op s k hg.2 hk)
      · cases h
  | .snippet _ _, op, sc, xs, _, h => by simp only [dNode] at h; cases E.pure_ok h; exact H.nil op
  | .constTag _ _, op, sc, xs, _, h => by simp only [dNode] at h; cases E.pure_ok h; exact H.nil op
  | .render f args opt, op, sc, xs, _, h => by
    simp only [dNode] at h
    split at h
    · peel h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact H.blk M _ (HC op s d.body k (hP.1 _ d hd) hk)
      · cases h
    · split at h
      · cases E.pure_ok h; exact H.nil op
      · cases h
    · split at h
      · cases E.pure_ok h; exact H.nil op
      · cases h
  | .comp name props snips, op, sc, xs, _, h => by
    simp only [dNode] at h
    peel h
    split at h
    · rename_i d hd
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact H.blk M _ (HC op s d.body k (hP.2 _ d hd) hk)
    · cases h
  | .boundary failed cs, op, sc, xs, hg, h => by
    simp only [tagsN] at hg
    simp only [dNode] at h
    split at h
    · rename_i f hf
      cases E.pure_ok h
      obtain ⟨s, -, hf⟩ := E.bind_ok hf
      exact H.blk M _ (dList_law cs op s f hg hf)
    · split at h
      · split at h
        · rename_i d hd
          peel h
          obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact H.blk M _ (HC op s d.body k (hP.1 _ d hd) hk)
        · cases h
      · cases h
    · cases h
end

end law

/-- A `Law` holds for every successful rendering: of any fragment, in any scope, inside any open elements, with
    the components and snippets that it renders. -/
theorem dRender_law (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool) {G : String → Bool}
    {Q : List String → List (DNode L) → List Rep → Prop} (H : Law dev G Q) (hP : tagsP G P) :
    ∀ (n : Nat) (op : List String) (sc : Scope V) (ns : List RNode) (xs : Out L), tagsL G ns = true →
      dRender P D M dev n op sc ns = .ok xs → Q op xs.1 xs.2
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, op, sc, ns, xs, hg, h => by
    simp only [dRender] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact dList_law P D M dev (dRender P D M dev n) H hP (fun op sc ns xs => dRender_law P D M dev H hP n op sc ns xs)
      ns op s xs hg h

/-! ## The nesting check -/

mutual
/-- The elements of a node with the names of the elements around them, the parent first, in document order,
    when the node is inside the elements `op`. -/
def elems1 {L : Type} (op : List String) : DNode L → List (String × List String)
  | .element _ n _ _ cs =>
    (if isSpecialTag (String.ofList n) then [] else [(String.ofList n, op)]) ++ elemsL (enter (String.ofList n) op) cs
  | _ => []
/-- `elems1` of each node of a list. -/
def elemsL {L : Type} (op : List String) : List (DNode L) → List (String × List String)
  | [] => []
  | x :: xs => elems1 op x ++ elemsL op xs
end

theorem elemsL_append (op : List String) (a b : List (DNode L)) : elemsL op (a ++ b) = elemsL op a ++ elemsL op b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [elemsL, ih]

theorem mem_farChecks (n : String) (r : Rep) : ∀ (outer inner : List String), r ∈ farChecks n inner outer ↔
    ∃ i, outer[i]? = some r.other ∧ r.child = n ∧ r.direct = false ∧
      isValidDescendant n (inner ++ outer.take (i + 1)) = false
  | [], inner => by simp [farChecks]
  | a :: outer, inner => by
    simp only [farChecks, List.mem_append, mem_farChecks n r outer (inner ++ [a])]
    constructor
    · rintro (h | ⟨i, h1, h2, h3, h4⟩)
      · split at h
        · cases h
        · rename_i hv
          simp only [List.mem_singleton] at h
          subst h
          exact ⟨0, by simp, rfl, rfl, by simpa using hv⟩
      · exact ⟨i + 1, by simpa using h1, h2, h3, by simpa using h4⟩
    · rintro ⟨i, h1, h2, h3, h4⟩
      cases i with
      | zero =>
        left
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        simp only [Nat.zero_add, List.take_succ_cons, List.take_zero] at h4
        simp only [h4, Bool.false_eq_true, ite_false, List.mem_singleton]
        cases r; simp_all
      | succ i => exact .inr ⟨i, by simpa using h1, h2, h3, by simpa using h4⟩

/-- The reports for an element are the violations of html.placement.ssr-dev: IsValidChild is false for the
    parent, or IsValidDescendant is false for the ancestors up to one beyond the parent. -/
theorem mem_checks (n : String) (op : List String) (r : Rep) : r ∈ checks n op ↔ r.child = n ∧
    ((r.direct = true ∧ op[0]? = some r.other ∧ isValidChild n r.other = false) ∨
      (r.direct = false ∧ ∃ i, op[i + 1]? = some r.other ∧ isValidDescendant n (op.take (i + 2)) = false)) := by
  cases op with
  | nil => simp [checks]
  | cons p outer =>
    simp only [checks, List.mem_append, mem_farChecks]
    constructor
    · rintro (h | ⟨i, h1, h2, h3, h4⟩)
      · split at h
        · cases h
        · rename_i hv
          simp only [List.mem_singleton] at h
          subst h
          exact ⟨rfl, .inl ⟨rfl, rfl, by simpa using hv⟩⟩
      · exact ⟨h2, .inr ⟨h3, i, by simpa using h1, by simpa using h4⟩⟩
    · rintro ⟨h2, ⟨h3, h1, h4⟩ | ⟨h3, i, h1, h4⟩⟩
      · left
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        rw [h1, h4]
        cases r; simp_all
      · exact .inr ⟨i, by simpa using h1, h2, h3, by simpa using h4⟩

/-- The reports of an output tree: in development mode, those of each element with the elements around it. -/
def reportsOf {L : Type} (dev : Bool) (op : List String) (xs : List (DNode L)) : List Rep :=
  if dev then (elemsL op xs).flatMap fun e => checks e.1 e.2 else []

theorem reports_law (dev : Bool) : Law (L := L) dev (fun _ => true) (fun op xs r => r = reportsOf dev op xs) where
  nil op := by simp [reportsOf, elemsL]
  leaf op x hx := by
    cases x with
    | element ns n as ls cs => exact absurd rfl (hx ns n as ls cs)
    | _ => simp [reportsOf, elemsL, elems1]
  app op a b r s h1 h2 := by
    subst h1 h2
    cases dev <;> simp [reportsOf, elemsL_append]
  regular op ns t as k r _ h := by
    subst h
    cases dev <;> cases hs : isSpecialTag t <;> simp [reportsOf, elemsL, elems1, opened, hs]
  dynamic op ns t as k r _ _ h := by
    subst h
    cases dev <;> cases hs : isSpecialTag t <;> simp [reportsOf, elemsL, elems1, opened, hs]

/-- **svelte-element.server.placement-dev**, as an equation: the reports of a rendering are those of the elements
    of its output, in document order, each checked with the elements around it in the output, whatever constructs,
    components and snippets are between them. The output tree does not tell which elements a `svelte:element`
    rendered: its rendered tag takes part in the check as that of a regular element. In production mode there is
    none. -/
theorem reports_tree (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool) (n : Nat) (op : List String) (sc : Scope V)
    (ns : List RNode) (xs : List (DNode L)) (r : List Rep) (h : dRender P D M dev n op sc ns = .ok (xs, r)) :
    r = reportsOf dev op xs :=
  dRender_law P D M dev (reports_law dev) (tagsP_true P) n op sc ns (xs, r) (tagsL_true ns) h

/-- **svelte-element.server.placement-dev**, as a condition: in development mode, a rendering reports the element
    `child` in `other` exactly when an element with the tag `child` is in the output and its parent `other` or an
    ancestor `other` further outwards does not admit it (IsValidChild, IsValidDescendant). -/
theorem reports_iff (P : Prog) (D : DCtx V) (M : Markers) (n : Nat) (sc : Scope V) (ns : List RNode)
    (xs : List (DNode L)) (r : List Rep) (h : dRender P D M true n [] sc ns = .ok (xs, r)) (x : Rep) :
    x ∈ r ↔ ∃ op, (x.child, op) ∈ elemsL [] xs ∧
      ((x.direct = true ∧ op[0]? = some x.other ∧ isValidChild x.child x.other = false) ∨
        (x.direct = false ∧ ∃ i, op[i + 1]? = some x.other ∧ isValidDescendant x.child (op.take (i + 2)) = false)) := by
  rw [reports_tree P D M true n [] sc ns xs r h]
  simp only [reportsOf, ite_true, List.mem_flatMap, mem_checks]
  constructor
  · rintro ⟨⟨m, op⟩, h1, h2, h3⟩; cases h2; exact ⟨op, h1, h3⟩
  · rintro ⟨op, h1, h2⟩; exact ⟨(x.child, op), h1, rfl, h2⟩

/-! ## Valid names -/

/-- Every character of a valid tag name is one of a potential custom element name: none ends or changes a tag
    (`<`, `>`, `/`, `=`, a quote, white space), and none is a `:`. -/
theorem valid_chars {l : List Char} (h : dashedName l = true) : ∀ c ∈ l, SvelteStatic.Unified.isPcen c = true := by
  have hs : ∀ p : List Char, SvelteStatic.Unified.simpleName p = true → ∀ c ∈ p, SvelteStatic.Unified.isPcen c = true := by
    intro p hp c hc
    cases p with
    | nil => cases hc
    | cons a as =>
      simp only [SvelteStatic.Unified.simpleName, Bool.and_eq_true, List.all_eq_true] at hp
      have : SvelteStatic.Unified.isAlnum c = true := by
        rcases List.mem_cons.mp hc with rfl | hc
        · simp [SvelteStatic.Unified.isAlnum, hp.1]
        · exact hp.2 c hc
      simp [SvelteStatic.Unified.isPcen, this]
  rcases (SvelteStatic.Unified.dashedName_iff l).mp h with h | ⟨p, r, rfl, hp, hr⟩
  · exact hs l h
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hs p hp c hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · exact hr c hc

/-- A valid tag name is not the name of a special element of the template: it has no `:`. -/
theorem valid_not_special {t : String} (h : dashedName t.toList = true) : isSpecialTag t = false := by
  cases hs : isSpecialTag t with
  | false => rfl
  | true =>
    exfalso
    have key : ∀ u ∈ specialTags, ':' ∈ u.toList := by decide
    have := valid_chars h ':' (key t (by simpa [isSpecialTag] using hs))
    revert this; decide

mutual
/-- The names of the elements of a node, at any depth. -/
def names1 {L : Type} : DNode L → List Str
  | .element _ n _ _ cs => n :: namesL cs
  | _ => []
/-- `names1` of each node of a list. -/
def namesL {L : Type} : List (DNode L) → List Str
  | [] => []
  | x :: xs => names1 x ++ namesL xs
end

theorem namesL_append (a b : List (DNode L)) : namesL (a ++ b) = namesL a ++ namesL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [namesL, ih]

theorem names_law (dev : Bool) (G : String → Bool) :
    Law (L := L) dev G (fun _ xs _ => ∀ n ∈ namesL xs, G (String.ofList n) = true ∨ dashedName n = true) where
  nil op := by simp [namesL]
  leaf op x hx := by
    cases x with
    | element ns n as ls cs => exact absurd rfl (hx ns n as ls cs)
    | _ => simp [namesL, names1]
  app op a b r s h1 h2 := by
    intro n hn
    rw [namesL_append, List.mem_append] at hn
    exact hn.elim (h1 n) (h2 n)
  regular op ns t as k r hg h := by
    intro n hn
    simp only [namesL, names1, List.append_nil, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact .inl (by simpa using hg)
    · exact h n hn
  dynamic op ns t as k r hv _ h := by
    intro n hn
    simp only [namesL, names1, List.append_nil, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact .inr hv
    · exact h n hn

/-- **svelte-element.server.invalid-tag**, for whole renderings: when a rendering succeeds, in development or
    production mode, every element of its output has the tag of a regular element of the program or a name that
    matches the regular expression. So a `svelte:element` whose tag does not match has no output, wherever it is:
    the rendering throws, or a boundary replaced the content that contains it. -/
theorem names_valid (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool) (G : String → Bool) (hP : tagsP G P) (n : Nat)
    (op : List String) (sc : Scope V) (ns : List RNode) (hn : tagsL G ns = true) (xs : List (DNode L)) (r : List Rep)
    (h : dRender P D M dev n op sc ns = .ok (xs, r)) :
    ∀ m ∈ namesL xs, G (String.ofList m) = true ∨ dashedName m = true :=
  dRender_law P D M dev (names_law dev G) hP n op sc ns (xs, r) hn h

/-! ## One `svelte:element` -/

theorem ite_t {α : Sort _} {b : Bool} {x y : α} (h : b = true) : (if b = true then x else y) = x := by simp [h]
theorem ite_f {α : Sort _} {b : Bool} {x y : α} (h : b = false) : (if b = true then x else y) = y := by simp [h]

section one
variable (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool)
  (call : List String → Scope V → List RNode → R V (Out L)) (op : List String) (sc : Scope V)
  {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode} {v : V} (hv : D.srv.eval sc te = .ok v)
include hv

/-- **svelte-element.server**, a falsy tag: nothing is output (the markers of hydration are comments); the
    attributes and the content are not evaluated. -/
theorem dynamic_falsy (ht : D.srv.truthy v = false) :
    dNode P D M dev call op sc (.dynamic ns te as cs) = .ok (blk1 M .dynNone [], []) := by
  simp only [dNode, bind_ok_eq hv, ite_f ht]; rfl

variable (ht : D.srv.truthy v = true) {t : String} (hs : tagOf D dev v = .ok t)
include ht hs

/-- **svelte-element.server.invalid-tag**: a truthy tag that does not match the regular expression throws
    `dynamic_element_invalid_tag`, in development and production mode, whatever the attributes and the content
    are. -/
theorem dynamic_bad (hn : dashedName t.toList = false) :
    dNode P D M dev call op sc (.dynamic ns te as cs) = .error (.js (D.codeErr badTag)) := by
  simp only [dNode, bind_ok_eq hv, ite_t ht, bind_ok_eq hs, ite_f hn]; rfl

/-- The exception reaches the end of a fragment, after any nodes that are rendered: nothing is output. -/
theorem fragment_bad (hn : dashedName t.toList = false) : ∀ (pre post : List RNode) (a : Out L),
    dList P D M dev call op sc pre = .ok a →
      dList P D M dev call op sc (pre ++ .dynamic ns te as cs :: post) = .error (.js (D.codeErr badTag))
  | [], post, _, _ => by
    simp only [List.nil_append, dList, dynamic_bad P D M dev call op sc hv ht hs hn]; rfl
  | n :: pre, post, a, h => by
    simp only [dList] at h
    obtain ⟨x, hx, h⟩ := E.bind_ok h
    obtain ⟨y, hy, -⟩ := E.bind_ok h
    simp only [List.cons_append, dList, bind_ok_eq hx, fragment_bad hn pre post y hy]; rfl

variable (hn : dashedName t.toList = true) {d : EData V}
  (hd : srvData D.toSCtx (creationNs ns t) t true sc as = .ok d)
include hn hd

/-- **svelte-element.void**, **svelte-element.server**: a void tag gives an element without children, whatever the
    content of the `svelte:element` is: it is not evaluated, so it cannot throw, and it is not reported. -/
theorem dynamic_void (hvo : isVoid t.toList = true) :
    dNode P D M dev call op sc (.dynamic ns te as cs) =
      .ok (blk1 M .dynSome [.element (creationNs ns t) t.toList (dAttrs d) [] []], opened dev t op) := by
  simp only [dNode, bind_ok_eq hv, ite_t ht, bind_ok_eq hs, ite_t hn, bind_ok_eq hd, ite_t hvo]
  show Except.ok _ = _
  simp

/-- **svelte-element.server**: another tag gives an element with the name, the attributes and the content. The
    content is rendered with the element as the innermost open one, and the element itself is checked inside the
    elements that are open there (svelte-element.server.placement-dev). -/
theorem dynamic_ok (hvo : isVoid t.toList = false) {s : Scope V} (hf : fragScope D.srv sc cs = .ok s) {k : Out L}
    (hk : dList P D M dev call (t :: op) s cs = .ok k) :
    dNode P D M dev call op sc (.dynamic ns te as cs) =
      .ok (blk1 M .dynSome [.element (creationNs ns t) t.toList (dAttrs d) [] k.1], opened dev t op ++ k.2) := by
  have hk' : dList P D M dev call (enter t op) s cs = .ok k := by
    rw [enter, ite_f (valid_not_special hn)]; exact hk
  simp only [dNode, bind_ok_eq hv, ite_t ht, bind_ok_eq hs, ite_t hn, bind_ok_eq hd, ite_f hvo, bind_ok_eq hf,
    bind_ok_eq hk']
  rfl

/-- **svelte-element.server.placement-dev**: the reports of a `svelte:element` with the rendered tag `t` are those
    of the regular element `t` with the same content, as the child of the open elements and as the parent and
    ancestor of its content; the attributes `as'` and the namespace of the regular element may be any. -/
theorem dynamic_like_regular (hvo : isVoid t.toList = false) {s : Scope V} (hf : fragScope D.srv sc cs = .ok s)
    {k : Out L} (hk : dList P D M dev call (t :: op) s cs = .ok k) (ns' : Ns) (as' : List RAttr) {d' : EData V}
    (hd' : srvData D.toSCtx ns' t false sc as' = .ok d') :
    ∃ x y, dNode P D M dev call op sc (.dynamic ns te as cs) = .ok (x, opened dev t op ++ k.2) ∧
      dNode P D M dev call op sc (.element ns' t as' cs) = .ok (y, opened dev t op ++ k.2) := by
  refine ⟨_, [.element ns' t.toList (dAttrs d') [] k.1], dynamic_ok P D M dev call op sc hv ht hs hn hd hvo hf hk, ?_⟩
  · have hk' : dList P D M dev call (enter t op) s cs = .ok k := by
      rw [enter, ite_f (valid_not_special hn)]; exact hk
    simp only [dNode, bind_ok_eq hd', bind_ok_eq hf, bind_ok_eq hk']; rfl

end one

/-! ## The text of one `svelte:element` -/

/-- The text of a comment. -/
def cm (m : Str) : Str := ['<', '!', '-', '-'] ++ m ++ ['-', '-', '>']

theorem serXL_append (a b : List (DNode L)) : serXL (a ++ b) = serXL a ++ serXL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [serXL, ih]

theorem serXL_blk (M : Markers) (b : Branch) (c : List (DNode L)) :
    serXL (blk1 M b c) = cm (M.opening b) ++ serXL c ++ (cm M.sep ++ cm M.close) := by
  simp [blk1, serXL, serX, serXL_append, cm]

/-- Whether the content of the element is written as the text of its nodes: not of a raw text element or an
    escapable raw text element of HTML. -/
def ordinary (ns : Ns) (n : Str) : Bool := !rcIn ns n && !rawIn ns n

/-- **svelte-element.server**, the text: between two comments of hydration (`o`, `c`), which are the whole output
    of a falsy tag, the server writes for a truthy tag the start tag with that name and the serialized attributes,
    the content and the end tag; for a void element name only the start tag. The output of every rendering that
    does not throw is one of these three. For `title` and `textarea` see `rcdata`. -/
theorem dynamic_text (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool)
    (call : List String → Scope V → List RNode → R V (Out L)) (op : List String) (sc : Scope V) {ns : Ns} {te : Js}
    {as : List RAttr} {cs : List RNode} {xs : List (DNode L)} {r : List Rep}
    (h : dNode P D M dev call op sc (.dynamic ns te as cs) = .ok (xs, r)) :
    ∃ v o, D.srv.eval sc te = .ok v ∧
      (D.srv.truthy v = false → serXL xs = cm o ++ (cm M.sep ++ cm M.close)) ∧
      (D.srv.truthy v = true → ∃ t d, tagOf D dev v = .ok t ∧ dashedName t.toList = true ∧
        srvData D.toSCtx (creationNs ns t) t true sc as = .ok d ∧
        (isVoid t.toList = true →
          serXL xs = cm o ++ ('<' :: t.toList ++ serAttrs (dAttrs d) ++ ['>']) ++ (cm M.sep ++ cm M.close)) ∧
        (isVoid t.toList = false → ∃ s k, fragScope D.srv sc cs = .ok s ∧
          dList P D M dev call (t :: op) s cs = .ok k ∧
          (ordinary (creationNs ns t) t.toList = true → serXL xs = cm o ++
            ('<' :: t.toList ++ serAttrs (dAttrs d) ++ ['>'] ++ preLF (creationNs ns t) t.toList k.1 ++ serXL k.1 ++
              ('<' :: '/' :: t.toList ++ ['>'])) ++ (cm M.sep ++ cm M.close)))) := by
  have h0 := h
  simp only [dNode] at h
  obtain ⟨v, hv, h⟩ := E.bind_ok h
  refine ⟨v, if D.srv.truthy v then M.opening .dynSome else M.opening .dynNone, hv, fun ht => ?_, fun ht => ?_⟩
  · rw [dynamic_falsy P D M dev call op sc hv ht] at h0
    cases h0
    rw [serXL_blk, ite_f ht]; simp [serXL]
  · rw [ite_t ht] at h ⊢
    obtain ⟨t, hs, h⟩ := E.bind_ok h
    split at h
    · rename_i hn
      obtain ⟨d, hd, h⟩ := E.bind_ok h
      refine ⟨t, d, hs, hn, hd, fun hvo => ?_, fun hvo => ?_⟩
      · rw [dynamic_void P D M dev call op sc hv ht hs hn hd hvo] at h0
        cases h0
        rw [serXL_blk]; simp [serXL, serX, hvo]
      · rw [ite_f hvo] at h
        obtain ⟨s, hf, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        rw [enter, ite_f (valid_not_special hn)] at hk
        refine ⟨s, k, hf, hk, fun ho => ?_⟩
        rw [dynamic_ok P D M dev call op sc hv ht hs hn hd hvo hf hk] at h0
        cases h0
        simp only [ordinary, Bool.and_eq_true, Bool.not_eq_true'] at ho
        rw [serXL_blk]; simp [serXL, serX, hvo, ho.1, ho.2]
    · cases h

/-! ## The content of a void element on the client -/

/-- The element names that the HTML fragment serialization algorithm writes without content and end tag
    ([HTML, serializes as void](https://html.spec.whatwg.org/multipage/parsing.html#serializes-as-void)). They are not
    the void element names of the component syntax (sec-void-elements): `command` is not one of them. -/
def htmlVoidNames : List Str :=
  ["area", "base", "basefont", "bgsound", "br", "col", "embed", "frame", "hr", "img", "input", "keygen", "link",
   "meta", "param", "source", "track", "wbr"].map String.toList

/-- Whether an element serializes as void: only HTML elements do. -/
def serializesAsVoid (ns : Ns) (n : Str) : Bool := isHtml ns && htmlVoidNames.contains n

/-- The start tag of the HTML fragment serialization algorithm, with the escaping `ea` of attribute values. -/
def outerStart (ea : Str → Str) (n : Str) (as : List (Str × Str)) : Str :=
  '<' :: n ++ as.flatMap (fun a => ' ' :: a.1 ++ '=' :: '"' :: ea a.2 ++ ['"']) ++ ['>']

mutual
/-- The HTML fragment serialization algorithm
    ([HTML](https://html.spec.whatwg.org/multipage/parsing.html#serialising-html-fragments)), what `outerHTML` gives,
    with its escaping of attribute values `ea` and of texts `et` as parameters. The markup of an HTML tag is kept as
    it is; the raw text elements, whose text is not escaped, are not distinguished. -/
def outer1 (ea et : Str → Str) {L : Type} : DNode L → Str
  | .text d => et d
  | .comment d => ['<', '!', '-', '-'] ++ d ++ ['-', '-', '>']
  | .element ns n as _ cs =>
    outerStart ea n as ++ (if serializesAsVoid ns n then [] else outerL ea et cs ++ '<' :: '/' :: n ++ ['>'])
  | .raw h => h
/-- `outer1` of each node of a list. -/
def outerL (ea et : Str → Str) {L : Type} : List (DNode L) → Str
  | [] => []
  | x :: xs => outer1 ea et x ++ outerL ea et xs
end

/-- Every void element name of the component syntax except `command` serializes as void in HTML. -/
theorem void_serializes (n : Str) (hv : isVoid n = true) (hc : n ≠ "command".toList) :
    serializesAsVoid .html n = true := by
  have key : ∀ m ∈ voidNames, m ≠ "command".toList → serializesAsVoid .html m = true := by decide
  refine key n ?_ hc
  simpa [isVoid] using hv

/-- What the client renders for a `svelte:element`, and its HTML serialization: the start tag, and the content `kids`
    with an end tag exactly when the element does not serialize as void. -/
theorem client_outer (P : Prog) (C : RCtx V) (n : Nat) (sc : Scope V) {ns : Ns} {te : Js} {as : List RAttr}
    {cs : List RNode} {s : Scope V} (hs : fragScope C sc [.dynamic ns te as cs] = .ok s) {v : V}
    (hv : C.eval s te = .ok v) (ht : C.truthy v = true) {t : String} (hst : C.string? v = some t) {ts : List (Tree V)}
    (h : render P C (n + 1) sc [.dynamic ns te as cs] = .ok ts) :
    ∃ d kids, attrsOf C true s as = .ok d ∧
      ts = [.elem (creationNs ns t) (normTag (creationNs ns t) t) d kids] ∧
      ∀ ea et, outerL ea et (domOfL ts) = outerStart ea (normTag (creationNs ns t) t).toList (dAttrs d) ++
        (if serializesAsVoid (creationNs ns t) (normTag (creationNs ns t) t).toList then []
         else outerL ea et (domOfL kids) ++ '<' :: '/' :: (normTag (creationNs ns t) t).toList ++ ['>']) := by
  simp only [render, bind_ok_eq hs, rList] at h
  obtain ⟨a, ha, h⟩ := E.bind_ok h
  obtain ⟨b, hb, h⟩ := E.bind_ok h
  cases E.pure_ok hb
  cases E.pure_ok h
  simp only [rNode, bind_ok_eq hv, ite_t ht, hst] at ha
  obtain ⟨d, hd, ha⟩ := E.bind_ok ha
  obtain ⟨s', -, ha⟩ := E.bind_ok ha
  obtain ⟨kids, -, ha⟩ := E.bind_ok ha
  cases E.pure_ok ha
  exact ⟨d, kids, hd, rfl, fun ea et => by simp [domOfL, domOf, outerL, outer1]⟩

/-- **svelte-element.void** on the client: when the created element is an HTML element whose name (after the
    conversion to ASCII lowercase) is a void element name other than `command`, its HTML serialization is the start tag
    alone, for every content `cs`, although the element has the children `kids` in the DOM. -/
theorem client_void (P : Prog) (C : RCtx V) (n : Nat) (sc : Scope V) {ns : Ns} {te : Js} {as : List RAttr}
    {cs : List RNode} {s : Scope V} (hs : fragScope C sc [.dynamic ns te as cs] = .ok s) {v : V}
    (hv : C.eval s te = .ok v) (ht : C.truthy v = true) {t : String} (hst : C.string? v = some t)
    (hns : creationNs ns t = .html) (hvo : isVoid (normTag .html t).toList = true)
    (hc : normTag .html t ≠ "command") {ts : List (Tree V)}
    (h : render P C (n + 1) sc [.dynamic ns te as cs] = .ok ts) :
    ∃ d kids, attrsOf C true s as = .ok d ∧ ts = [.elem .html (normTag .html t) d kids] ∧
      ∀ ea et, outerL ea et (domOfL ts) = outerStart ea (normTag .html t).toList (dAttrs d) := by
  obtain ⟨d, kids, h1, h2, h3⟩ := client_outer P C n sc hs hv ht hst h
  rw [hns] at h2 h3
  refine ⟨d, kids, h1, h2, fun ea et => ?_⟩
  rw [h3 ea et, ite_t (void_serializes _ hvo fun e => hc (String.toList_inj.mp e)), List.append_nil]

/-- What CreateDynamicElement (sec-createdynamicelement) gives for `command`, and for a void element name outside the
    HTML namespace: the HTML serialization has the content and an end tag. So svelte-element.void, read for these
    elements too, contradicts step 4 of that algorithm. -/
theorem client_void_shown (P : Prog) (C : RCtx V) (n : Nat) (sc : Scope V) {ns : Ns} {te : Js} {as : List RAttr}
    {cs : List RNode} {s : Scope V} (hs : fragScope C sc [.dynamic ns te as cs] = .ok s) {v : V}
    (hv : C.eval s te = .ok v) (ht : C.truthy v = true) {t : String} (hst : C.string? v = some t)
    (hc : creationNs ns t ≠ .html ∨ normTag (creationNs ns t) t = "command") {ts : List (Tree V)}
    (h : render P C (n + 1) sc [.dynamic ns te as cs] = .ok ts) :
    ∃ d kids, ts = [.elem (creationNs ns t) (normTag (creationNs ns t) t) d kids] ∧
      ∀ ea et, outerL ea et (domOfL ts) = outerStart ea (normTag (creationNs ns t) t).toList (dAttrs d) ++
        (outerL ea et (domOfL kids) ++ '<' :: '/' :: (normTag (creationNs ns t) t).toList ++ ['>']) := by
  obtain ⟨d, kids, -, h2, h3⟩ := client_outer P C n sc hs hv ht hst h
  refine ⟨d, kids, h2, fun ea et => ?_⟩
  have hf : serializesAsVoid (creationNs ns t) (normTag (creationNs ns t) t).toList = false := by
    rcases hc with hc | hc
    · cases he : creationNs ns t with
      | html => exact absurd he hc
      | _ => rfl
    · rw [hc]
      have : htmlVoidNames.contains "command".toList = false := by decide
      simp only [serializesAsVoid, this, Bool.and_false]
  rw [h3 ea et, ite_f hf]

/-! ## Without `svelte:element` -/

mutual
/-- No `svelte:element` and no HTML tag in the node. -/
def plainN : RNode → Bool
  | .dynamic _ _ _ _ => false
  | .html _ => false
  | .element _ _ _ cs => plainL cs
  | .ifb _ c a => plainL c && plainL a
  | .each _ _ _ _ b f => plainL b && plainL f
  | .key _ b => plainL b
  | .await _ p _ t _ c _ => plainL p && plainL t && plainL c
  | .boundary _ cs => plainL cs
  | _ => true
/-- `plainN` of each node. -/
def plainL : List RNode → Bool
  | [] => true
  | n :: ns => plainN n && plainL ns
end

/-- `plainL` of the snippets and components of a program. -/
def plainP (P : Prog) : Prop :=
  (∀ sid d, P.snip sid = some d → plainL d.body = true) ∧ (∀ name d, P.comp name = some d → plainL d.body = true)

/-- The nodes of a result. -/
def nodesOf (x : R V (Out L)) : R V (List (DNode L)) := x.map (·.1)

theorem link {y : R V (Out L)} {y' : R V (List (DNode L))} (h : nodesOf y = y') {F : Out L → R V (Out L)}
    {F' : List (DNode L) → R V (List (DNode L))} (hF : ∀ k, nodesOf (F k) = F' k.1) :
    nodesOf (y >>= F) = y' >>= F' := by
  subst h
  cases y with
  | error e => rfl
  | ok k => exact hF k

theorem link0 {α : Type} (y : R V α) {F : α → R V (Out L)} {F' : α → R V (List (DNode L))}
    (hF : ∀ a, nodesOf (F a) = F' a) : nodesOf (y >>= F) = y >>= F' := by
  cases y with
  | error e => rfl
  | ok k => exact hF k

theorem link_mapR {α : Type} {f : α → R V (Out L)} {f' : α → R V (List (DNode L))}
    (h : ∀ a, nodesOf (f a) = f' a) {F : List (Out L) → R V (Out L)}
    {F' : List (List (DNode L)) → R V (List (DNode L))} (hF : ∀ k, nodesOf (F k) = F' (k.map (·.1))) (l : List α) :
    nodesOf (mapR f l >>= F) = mapR f' l >>= F' := by
  have key : mapR f' l = (mapR f l).map (List.map (·.1)) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [mapR, ← h a, ih]
      cases f a with
      | error e => rfl
      | ok x => cases mapR f l <;> rfl
  rw [key]
  cases mapR f l with
  | error e => rfl
  | ok k => exact hF k

section plain
variable (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool)
  (call : List String → Scope V → List RNode → R V (Out L)) (call' : Scope V → List RNode → R V (List (DNode L)))
  (hP : plainP P) (HC : ∀ op sc ns, plainL ns = true → nodesOf (call op sc ns) = call' sc ns)
include hP HC

mutual
theorem dList_plain : ∀ (ns : List RNode) (op : List String) (sc : Scope V), plainL ns = true →
    nodesOf (dList P D M dev call op sc ns) = sList P D.toSCtx M call' sc ns
  | [], _, _, _ => rfl
  | n :: ns, op, sc, h => by
    simp only [plainL, Bool.and_eq_true] at h
    simp only [dList, sList]
    exact link (dNode_plain n op sc h.1) fun a => link (dList_plain ns op sc h.2) fun b => rfl

theorem dNode_plain : ∀ (n : RNode) (op : List String) (sc : Scope V), plainN n = true →
    nodesOf (dNode P D M dev call op sc n) = sNode P D.toSCtx M call' sc n
  | .text parts, op, sc, _ => by simp only [dNode, sNode]; exact link0 _ fun s => rfl
  | .html e, op, sc, h => by simp [plainN] at h
  | .element ns tag as cs, op, sc, h => by
    simp only [plainN] at h
    simp only [dNode, sNode]
    exact link0 _ fun d => link0 _ fun s => link (dList_plain cs _ s h) fun k => rfl
  | .dynamic _ _ _ _, _, _, h => by simp [plainN] at h
  | .ifb t c a, op, sc, h => by
    simp only [plainN, Bool.and_eq_true] at h
    simp only [dNode, sNode]
    refine link0 _ fun v => ?_
    split
    · exact link0 _ fun s => link (dList_plain c op s h.1) fun k => rfl
    · exact link0 _ fun s => link (dList_plain a op s h.2) fun k => rfl
  | .each coll ctx idx key body fb, op, sc, h => by
    simp only [plainN, Bool.and_eq_true] at h
    simp only [dNode, sNode]
    refine link0 _ fun v => link0 _ fun xs => link0 _ fun scs => ?_
    split
    · exact link0 _ fun s => link (dList_plain fb op s h.2) fun k => rfl
    · exact link_mapR (fun s0 => link0 _ fun s => dList_plain body op s h.1) (fun k => rfl) scs
  | .key e body, op, sc, h => by
    simp only [plainN] at h
    simp only [dNode, sNode]
    exact link0 _ fun s => link (dList_plain body op s h) fun k => rfl
  | .await e pend tp tb cp cb hasCatch, op, sc, h => by
    simp only [plainN, Bool.and_eq_true] at h
    simp only [dNode, sNode]
    refine link0 _ fun v => link0 _ fun st => ?_
    cases st with
    | pending => exact link0 _ fun s => link (dList_plain pend op s h.1.1) fun k => rfl
    | value w => cases tp <;> exact link0 _ fun bs => link0 _ fun s => link (dList_plain tb op s h.1.2) fun k => rfl
    | rejected w =>
      dsimp only
      split
      · cases cp <;> exact link0 _ fun bs => link0 _ fun s => link (dList_plain cb op s h.2) fun k => rfl
      · rfl
  | .snippet _ _, _, _, _ => rfl
  | .constTag _ _, _, _, _ => rfl
  | .render f args opt, op, sc, _ => by
    simp only [dNode, sNode]
    cases sc.lookup f with
    | none => dsimp only; split <;> rfl
    | some b =>
      cases b with
      | val v => dsimp only; split <;> rfl
      | snip sid clo =>
        refine link0 _ fun vs => ?_
        cases hd : P.snip sid with
        | none => rfl
        | some d => exact link0 _ fun s => link (HC op s d.body (hP.1 _ d hd)) fun k => rfl
  | .comp name props snips, op, sc, _ => by
    simp only [dNode, sNode]
    refine link0 _ fun vals => ?_
    cases hd : P.comp name with
    | none => rfl
    | some d => exact link0 _ fun s => link (HC op s d.body (hP.2 _ d hd)) fun k => rfl
  | .boundary failed cs, op, sc, h => by
    simp only [plainN] at h
    simp only [dNode, sNode]
    have hc : nodesOf (do let s ← fragScope D.srv sc cs; dList P D M dev call op s cs) =
        (do let s ← fragScope D.srv sc cs; sList P D.toSCtx M call' s cs) :=
      link0 _ fun s => dList_plain cs op s h
    rw [← hc]
    generalize (do let s ← fragScope D.srv sc cs; dList P D M dev call op s cs) = y
    cases y with
    | ok f => rfl
    | error e =>
      cases e with
      | model m => rfl
      | js e =>
        simp only [nodesOf, Except.map]
        cases failed with
        | none => rfl
        | some sid =>
          cases ht : D.transformError with
          | none => rfl
          | some tf =>
            dsimp only
            cases hd : P.snip sid with
            | none => rfl
            | some d =>
              exact link0 _ fun e' => link0 _ fun s => link (HC op s d.body (hP.1 _ d hd)) fun k => rfl
end

end plain

/-- Without `svelte:element` and HTML tags in a fragment and in the snippets and components of the program, the
    rendering gives the nodes of `sRender` (sec-annex-d-ssr-render), and throws what it throws, inside any open
    elements and in both modes. -/
theorem dRender_plain (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool) (hP : plainP P) :
    ∀ (n : Nat) (op : List String) (sc : Scope V) (ns : List RNode), plainL ns = true →
      nodesOf (dRender (L := L) P D M dev n op sc ns) = sRender P D.toSCtx M n sc ns
  | 0, _, _, _, _ => rfl
  | n + 1, op, sc, ns, h => by
    simp only [dRender, sRender]
    exact link0 _ fun s => dList_plain P D M dev _ _ hP (dRender_plain P D M dev hP n) ns op s h

end SvelteSSR.Pkg16SpecialElements10
