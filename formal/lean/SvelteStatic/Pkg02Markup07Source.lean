/-
  Annex D.3 (SvelteStatic), work package 02-markup-07: ClassifyElement step 1 (sec-classifyelement) for
  the abstract syntax of every source text (markup.classify.special): an element whose tag name begins
  with `svelte:` is the special element of its name, or has the form `special unknown` when the name is
  none of the ten names. The second case is the one that the early error `svelte_meta_invalid_tag`
  reports (`Pkg02Markup07.lean`).
-/
import SvelteStatic.Pkg02Markup06Source
import SvelteSyntax.Pkg16SpecialElements03Tree
import SvelteSyntax.Pkg02Markup04

namespace SvelteStatic.Pkg02Markup07

open SvelteCore SvelteStatic.XCtx SvelteSyntax SvelteSyntax.Build SvelteSyntax.Generated
open SvelteSyntax.Pkg02Markup02 (Occurs cps_eq)
open SvelteSyntax.Pkg02Markup03 (TagAt)
open SvelteSyntax.Pkg02Markup04 (Props Unicode Class kSvelte)
open SvelteSyntax.Pkg16SpecialElements03 (Name)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop)

variable {C : Build.Ctx} {X : Ext} {c : Component}

/-- The names of the special elements (sec-classifyelement, step 1.a). -/
def specialNames : List String :=
  ["svelte:head", "svelte:options", "svelte:window", "svelte:document", "svelte:body", "svelte:element",
   "svelte:component", "svelte:self", "svelte:fragment", "svelte:boundary"]

/-- The names of sec-classifyelement are `svelte:options` and those of the nine productions of
    sec-special-elements-syntax-grammar. -/
theorem mem_specialNames (s : String) : s ∈ specialNames ↔ s = "svelte:options" ∨ ∃ n : Name, s = n.text := by
  constructor
  · intro h
    simp only [specialNames, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr ⟨.head, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨.window, rfl⟩
    · exact .inr ⟨.document, rfl⟩
    · exact .inr ⟨.body, rfl⟩
    · exact .inr ⟨.element, rfl⟩
    · exact .inr ⟨.component, rfl⟩
    · exact .inr ⟨.self, rfl⟩
    · exact .inr ⟨.fragment, rfl⟩
    · exact .inr ⟨.boundary, rfl⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · simp [specialNames]
    · cases n <;> simp [specialNames, Name.text]

/-- An element with the form `special unknown` has none of the ten names: the grammar tries
    `SpecialElementUnknown` after the nine other productions, and its lookahead excludes
    `svelte:options` (sec-special-elements-syntax-grammar). -/
theorem unknown_name (h : construct C X = some c) {md} {e : Element} (ho : Occurs c md (.element e))
    (hf : e.form = .special .unknown) {w : List Nat} (x : TagAt C.S e.span.start w) :
    w ≠ stringToCps "svelte:options" ∧ ∀ n : Name, w ≠ n.word := by
  obtain ⟨root, cs, H⟩ := Pkg02Markup03.construct_source h
  rcases Pkg16SpecialElements03.occurs_origin H ho with h | ⟨t, hp, he, i, j, us, rfl | rfl⟩
  · exact absurd rfl (h e)
  · have hk := Pkg02Markup03.part_complete H.ok hp
    rw [Pkg02Markup03.nodeD_eq hk] at he
    obtain ⟨k, F, hn, rfl⟩ := Pkg16SpecialElements03.special_tree H.good hp hk he.symm hf
    have mem := fun {t : PNode} => List.mem_singleton.mpr (rfl : t = t)
    have hp' : Pkg02Markup03.Part root (.node NT.SpecialElementTag i j F) :=
      .child (.child (.child (.child hp mem) mem) mem) mem
    have hpk : Pkg02Markup03.Part root (.node k i j [.node NT.SpecialElementTag i j F]) :=
      .child (.child (.child hp mem) mem) mem
    obtain ⟨hi, he'⟩ := Pkg16SpecialElements03.node_eq (C := C) hn hk
    have he2 := Node.element.inj (he.trans he')
    cases (H.good _ hp').1 with
    | node hm _ =>
    obtain ⟨b, Δ, Δ', hb, hx⟩ := hm
    rw [Pkg09ControlFlow01.r126] at hb; cases hb
    obtain ⟨v, h1, h2, h3⟩ := Pkg16SpecialElements03.tag_shape (form := .special (specialKind k)) (by simp) hx hi
    rw [← he2] at h1 h2 h3
    cases x.unique h1.text.1
    have ht := h1.text
    rw [h3] at ht x
    clear h1
    have hk125 : k = 125 := by
      rw [h2] at hf
      have := ElementForm.special.inj hf
      simp only [Pkg16SpecialElements03.kinds, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd this (by decide)
    subst hk125
    constructor
    · rintro rfl
      cases (H.good _ hpk).1 with
      | node hm _ =>
      obtain ⟨b, Δ₂, Δ₂', hb, hx⟩ := hm
      rw [show grammar.rules[125]? = some rule125 by decide +kernel] at hb; cases hb
      obtain ⟨_, _, _, _, h4, -, -⟩ := Pkg02Markup02.inv_seq_some hx
      obtain ⟨r, h5, h6⟩ := Pkg02Markup02.inv_and h4
      cases r with
      | none => cases h6
      | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      obtain ⟨_, _, _, _, h7, h8, -⟩ := Pkg02Markup02.inv_seq_some h5
      obtain ⟨-, rfl, rfl, -⟩ := Pkg02Markup02.lit_some h7
      obtain ⟨r, h9, h10⟩ := Pkg02Markup02.inv_not h8
      cases r with
      | some _ => cases h10
      | none =>
      have hw : stringToCps "svelte:options" = kSvelte ++ [111, 112, 116, 105, 111, 110, 115] := by decide +kernel
      have hname := x.name
      have hstop := x.stop
      rw [hw] at hname hstop
      have hl := (Pkg09ControlFlow01.lit_append.mp hname).2
      obtain ⟨q, hq⟩ := Pkg15Components01.ref23_of_stop (X := X) (Γ := _) hstop
      have := h9.toMatch.det (.seqOk (Pkg09ControlFlow01.lit_run hl) hq)
      cases this
    · rintro n rfl
      cases (H.good _ hp).1 with
      | node hm _ =>
      obtain ⟨b, Δ₂, Δ₂', hb, hx⟩ := hm
      obtain ⟨G, hG⟩ := Pkg16SpecialElements03.node_some (n := n) (ht.env Δ₂)
      have := (MatchT.ref hb hx).det hG
      rw [Option.map_some, show ∀ cs, grammar.node NT.Node i j cs = [.node NT.Node i j cs] from fun cs => by
        unfold Grammar.node; rw [show grammar.hidden NT.Node = false by decide +kernel]; rfl] at this
      have hn : 125 = n.nt := by
        simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, PNode.node.injEq, and_true, true_and] at this
        exact this.1
      cases n <;> exact absurd hn (by decide)
  · have hk := Pkg02Markup03.part_complete H.ok hp
    rw [Pkg02Markup03.nodeD_eq hk] at he
    exfalso
    rw [node.eq_def] at he
    simp only at he
    rw [dite_eq_right (by decide)] at he
    cases (H.good _ hp).1 with
    | node hm _ =>
    obtain ⟨e', _, _, _, he', h1, -⟩ := Pkg02Markup03.omitted_case hm hk hp
    rw [node.eq_def] at he'
    simp only at he'
    rw [dite_eq_right (by decide)] at he'
    rw [Node.element.inj (he.trans he'), h1] at hf; cases hf

/-- An element that has the form of a special element of the nine productions has its name, and the
    element with the form `options` is `<svelte:options>` (sec-special-elements-syntax-grammar,
    sec-svelte-options-syntax). -/
theorem known_name (h : construct C X = some c) {md} {e : Element} (ho : Occurs c md (.element e))
    {w : List Nat} (x : TagAt C.S e.span.start w) (hn : e.name = cpsToString w) :
    (e.form = .options → w = stringToCps "svelte:options") ∧ ∀ n : Name, e.form = .special n.kind → w = n.word := by
  obtain ⟨root, cs, H⟩ := Pkg02Markup03.construct_source h
  constructor
  · intro hf
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := Pkg02Markup04.occurs_tree H ho
    rw [Pkg02Markup06.options_name _ _ hf] at hn
    exact (cps_eq (by decide)).mp hn.symm
  · intro n hf
    exact x.unique (Pkg16SpecialElements03.occurs_special h ho hf []).text.1

/-- **ClassifyElement step 1 for every source text** (markup.classify.special, sec-classifyelement): an
    element, at any depth, whose tag name begins with `svelte:` is
    - the `<svelte:options>` element or the special element of its name, when the name is one of the ten
      names of `specialNames`, and
    - an element with the form `special unknown` when it is not.

    `P`, `hU` and `hP` say how the external nonterminals of one code point answer
    (sec-external-unicode), and `hX` that the others match a part of the source text. -/
theorem svelte_form {P : Props} (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    (h : construct C X = some c) {md} {e : Element} (ho : Occurs c md (.element e)) {w : List Nat}
    (x : TagAt C.S e.span.start w) (hw : kSvelte <+: w) :
    (cpsToString w ∈ specialNames ∧
      ((cpsToString w = "svelte:options" ∧ e.form = .options) ∨
        ∃ n : Name, cpsToString w = n.text ∧ e.form = .special n.kind)) ∨
    (cpsToString w ∉ specialNames ∧ e.form = .special .unknown) := by
  have hc := Pkg02Markup04.element_class hX hU hP h ho x
  have hn : e.name = cpsToString w := by
    obtain ⟨i, v, m, ht⟩ := Pkg02Markup04.element_text hX hU hP h ho
    cases ht.begins; cases x.unique ht.tag; exact ht.name
  obtain ⟨h1, h2⟩ := known_name h ho x hn
  have known : ∀ n : Name, e.form = .special n.kind → cpsToString w = n.text := fun n hf => by
    rw [h2 n hf, Pkg16SpecialElements03.text_word]
  cases hf : e.form with
  | component => rw [hf] at hc; cases hc with
    | component hc => exact absurd hw (Pkg02Markup04.name_not_svelte hP hc)
    | special _ h _ => exact absurd rfl h
  | regular => rw [hf] at hc; cases hc with
    | regular _ h => exact absurd hw h
    | special _ _ h => exact absurd rfl h
  | options =>
    have : cpsToString w = "svelte:options" := (cps_eq (by decide)).mpr (h1 hf)
    exact .inl ⟨(mem_specialNames _).mpr (.inl this), .inl ⟨this, rfl⟩⟩
  | special k =>
    by_cases hk : ∃ n : Name, k = n.kind
    · obtain ⟨n, rfl⟩ := hk
      exact .inl ⟨(mem_specialNames _).mpr (.inr ⟨n, known n hf⟩), .inr ⟨n, known n hf, rfl⟩⟩
    · have hu : k = .unknown := by
        cases k with
        | unknown => rfl
        | head => exact absurd ⟨.head, rfl⟩ hk
        | window => exact absurd ⟨.window, rfl⟩ hk
        | document => exact absurd ⟨.document, rfl⟩ hk
        | body => exact absurd ⟨.body, rfl⟩ hk
        | element => exact absurd ⟨.element, rfl⟩ hk
        | boundary => exact absurd ⟨.boundary, rfl⟩ hk
        | component => exact absurd ⟨.component, rfl⟩ hk
        | self => exact absurd ⟨.self, rfl⟩ hk
        | fragment => exact absurd ⟨.fragment, rfl⟩ hk
      subst hu
      obtain ⟨h3, h4⟩ := unknown_name h ho hf x
      refine .inr ⟨fun hm => ?_, rfl⟩
      rcases (mem_specialNames _).mp hm with hm | ⟨n, hm⟩
      · exact h3 ((cps_eq (by decide)).mp hm)
      · refine h4 n ?_
        rw [Pkg16SpecialElements03.word_text]
        exact (cps_eq (by cases n <;> decide)).mp hm

/-- An element with the form `special unknown` has a tag name that begins with `svelte:` and is none of
    the ten names: no other element has this form (markup.classify.special). -/
theorem unknown_svelte {P : Props} (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    (h : construct C X = some c) {md} {e : Element} (ho : Occurs c md (.element e)) {w : List Nat}
    (x : TagAt C.S e.span.start w) (hf : e.form = .special .unknown) :
    kSvelte <+: w ∧ cpsToString w ∉ specialNames := by
  have hc := Pkg02Markup04.element_class hX hU hP h ho x
  rw [hf] at hc
  cases hc with
  | special hw _ _ =>
    refine ⟨hw, ?_⟩
    rcases svelte_form hX hU hP h ho x hw with ⟨-, ⟨-, h1⟩ | ⟨n, -, h1⟩⟩ | ⟨h1, -⟩
    · rw [hf] at h1; cases h1
    · rw [hf] at h1; cases n <;> cases h1
    · exact h1

end SvelteStatic.Pkg02Markup07
