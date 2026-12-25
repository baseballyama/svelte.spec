/-
  Annex D.7 (SvelteSSR), package 11-bindings-04: `bind:value` on a `select` (bind.server.select,
  html.select.server-compare).

  `server_select` gives the value `v` that the options of the `select` are compared with, and says of
  every option of its content, at any depth in the output (`optsL`: in `optgroup` elements, blocks,
  snippets and components, but not in another `select`), that it comes from an `option` of the source that
  is rendered there (`Reached`), and has the `selected` attribute exactly when the start tag of that option
  gives it or its value matches `v` (`OptionSpec`, `OptionOf`).
-/
import SvelteSSR.Pkg11Bindings04Reach

namespace SvelteSSR.Pkg11Bindings04

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.BindEventsExt (serverNo)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Options of the output -/

mutual
/-- The attributes and the content of every `option` element in a node satisfy `Q`; the content of a `select` in it is
    left out. -/
def optsN {L : Type} (Q : List (Str × Str) → List (DNode L) → Prop) : DNode L → Prop
  | .element _ n as _ cs => (n = "option".toList → Q as cs) ∧ (n ≠ "select".toList → optsL Q cs)
  | _ => True
/-- `optsN` for each node. -/
def optsL {L : Type} (Q : List (Str × Str) → List (DNode L) → Prop) : List (DNode L) → Prop
  | [] => True
  | n :: ns => optsN Q n ∧ optsL Q ns
end

/-! ## What the server says of an option -/

/-- An option with the value `v` matches the value of a `select` (html.select.server-compare): for a
    `select` with `multiple` whose value is an Array, SameValueZero of an element and `v`; otherwise
    IsStrictlyEqual. -/
def Matches (S : BCtx V) (s : Sel V) (v : V) : Prop :=
  (∀ xs, s.multiple = true → S.arr? s.val = some xs → ∃ y ∈ xs, S.sameValueZero y v = true) ∧
    ((s.multiple = false ∨ S.arr? s.val = none) → S.strictEq v s.val = true)

theorem matches_iff (S : BCtx V) (s : Sel V) (v : V) : matchesSel S s v = true ↔ Matches S s v := by
  simp only [matchesSel, Matches]
  cases hm : s.multiple <;> cases ha : S.arr? s.val <;> simp

/-- Whether an attribute is present. -/
def hasAttr (as : List (Str × Str)) (nm : String) : Prop := (as.lookup nm.toList).isSome = true

/-- What an `option` element of the source (`dyn = false`), or a `svelte:element` whose name is `option`, with the start tag `items` and the children `cs`, in the scope
    `sc`, gives when options read `sel`: `as` are its attributes and `ks` its content in the output. The
    attributes other than `selected` are those of its start tag, the content is rendered from `cs`, its
    value `v` (none for a content that is neither text nor one expression tag) is that of
    html.select.server-compare (`optionVal`), and it has the `selected` attribute exactly when its start tag
    gives it, or `v` matches the value of the `select`. -/
def OptionOf (P : BProg) (S : BCtx V) (Mk : Markers) (n : Nat) (sel : Option (Sel V)) (sc : Scope V) (ns : Ns)
    (dyn : Bool) (items : List BItem) (cs : List BNode) (as : List (Str × Str)) (ks : List (DNode Unit)) : Prop :=
  ∃ t v l l', startTag S ns "option" dyn items sc l = (.ok t, l') ∧
    (∀ nm, nm ≠ "selected" → nm ≠ "class" → nm ≠ "style" →
      as.lookup nm.toList = (dAttrs (dataOf "option" t)).lookup nm.toList) ∧
    Shows P S Mk n sel sc cs (contentOf "option" cs.isEmpty t) ks ∧
    (∀ s, sel = some s → optionVal S sc t.entries cs = .ok v) ∧
    (hasAttr as "selected" ↔ hasAttr (dAttrs (dataOf "option" t)) "selected" ∨
      ∃ s w, sel = some s ∧ v = some w ∧ Matches S s w)

/-- What is said of an `option` element of the output with the attributes `as` and the content `ks`, in a
    fragment `cs0` with the scope `s0` whose options read `sel`: it comes from an `option` element, or a
    `svelte:element` whose name is `option`, that is rendered in this fragment, and is as `OptionOf` says for
    that element. -/
def OptionSpec (P : BProg) (S : BCtx V) (Mk : Markers) (n : Nat) (sel : Option (Sel V)) (s0 : Scope V)
    (cs0 : List BNode) (as : List (Str × Str)) (ks : List (DNode Unit)) : Prop :=
  ∃ m sc nd, Reached P S Mk n sel s0 cs0 m sel sc nd ∧
    ((∃ ns items cs, nd = .element ns "option" items cs ∧ OptionOf P S Mk m sel sc ns false items cs as ks) ∨
      ∃ ns te items cs v t, nd = .dynamic ns te items cs ∧ S.srv.eval sc te = .ok v ∧ S.srv.string? v = some t ∧
        normTag (creationNs ns t) t = "option" ∧
        OptionOf P S Mk m sel sc (creationNs ns t) true items cs as ks)

theorem lookup_isSome_any (nm : String) (l : List (String × String)) :
    (l.lookup nm).isSome = l.any (·.1 == nm) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup, List.any_cons]
    by_cases h : nm = a
    · subst h; simp
    · have h1 : (nm == a) = false := by simpa using h
      have h2 : (a == nm) = false := by simpa using fun hh : a = nm => h hh.symm
      simp only [h1, h2, Bool.false_or, ih]

theorem hasAttr_dAttrs (d : EData V) (nm : String) (h1 : nm ≠ "class") (h2 : nm ≠ "style") :
    hasAttr (dAttrs d) nm ↔ d.attrs.any (·.1 == nm) = true := by
  rw [hasAttr, lookup_dAttrs d nm h1 h2, Option.isSome_map, lookup_isSome_any]

theorem option_spec {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {ks : List (DNode Unit)} {sel : Option (Sel V)} {ns : Ns} {sc : Scope V} {items : List BItem}
    {t : Start V} {l l' : Calls V} {cs : List BNode} {on dyn : Bool}
    (h : startTag S ns "option" dyn items sc l = (.ok t, l')) (ho : optionOn S sc sel t cs = .ok on)
    (hk : Shows P S Mk n sel sc cs (contentOf "option" cs.isEmpty t) ks) :
    OptionOf P S Mk n sel sc ns dyn items cs (dAttrs (addSelected on (dataOf "option" t))) ks := by
  suffices hs : ∃ v, Shows P S Mk n sel sc cs (contentOf "option" cs.isEmpty t) ks ∧
      (∀ s, sel = some s → optionVal S sc t.entries cs = .ok v) ∧
      (hasAttr (dAttrs (addSelected on (dataOf "option" t))) "selected" ↔
        hasAttr (dAttrs (dataOf "option" t)) "selected" ∨
        ∃ s w, sel = some s ∧ v = some w ∧ Matches S s w) by
    obtain ⟨v, h1, h2, h3⟩ := hs
    refine ⟨t, v, l, l', h, fun nm h1' h2' h3' => ?_, h1, h2, h3⟩
    rw [lookup_dAttrs _ nm h2' h3', lookup_dAttrs _ nm h2' h3']
    simp only [addSelected]
    split
    · have : (nm == "selected") = false := by simpa using h1'
      simp [List.lookup_append, List.lookup, this]
    · rfl
  have hadd : hasAttr (dAttrs (addSelected on (dataOf "option" t))) "selected" ↔
      hasAttr (dAttrs (dataOf "option" t)) "selected" ∨ on = true := by
    rw [hasAttr_dAttrs _ _ (by decide) (by decide), hasAttr_dAttrs _ _ (by decide) (by decide)]
    simp only [addSelected]
    cases on with
    | false => simp
    | true =>
      cases hh : ((dataOf "option" t).attrs.any fun x => x.1 == "selected") with
      | true => simp [hh]
      | false => simp
  simp only [optionOn] at ho
  cases sel with
  | none =>
    refine ⟨none, hk, by simp, hadd.trans ?_⟩
    cases E.pure_ok ho; simp
  | some s =>
    obtain ⟨v, hv, ho⟩ := E.bind_ok ho
    refine ⟨v, hk, fun _ _ => hv, hadd.trans (or_congr Iff.rfl ?_)⟩
    have ho := E.pure_ok ho
    rw [← ho]
    cases v with
    | none => simp
    | some w => simp [matches_iff]

/-- **An `option` in its place**: what an `option` element of the source gives, wherever it is. -/
theorem option_rendered {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)}
    {sc : Scope V} {ns : Ns} {items : List BItem} {cs : List BNode} {x : DNode Unit} {l l' : Calls V}
    (h : bNode P S Mk (bRender P S Mk n) sel sc (.element ns "option" items cs) l = (.ok [x], l')) :
    ∃ as ks, x = .element ns "option".toList as [] ks ∧ OptionOf P S Mk n sel sc ns false items cs as ks := by
  simp only [bNode] at h
  obtain ⟨t, l1, h1, h⟩ := M.bind_ok h
  have fin : ∀ ks m, Shows P S Mk n sel sc cs (contentOf "option" cs.isEmpty t) ks → (do
      let on ← liftR (if "option" = "option" then optionOn S sc sel t cs else pure false)
      pure [DNode.element ns "option".toList (dAttrs (addSelected on (dataOf "option" t))) [] ks] :
        M V (List (DNode Unit))) m = (.ok [x], l') →
      ∃ as ks, x = .element ns "option".toList as [] ks ∧ OptionOf P S Mk n sel sc ns false items cs as ks := by
    intro ks m hk k
    obtain ⟨on, m1, k1, k2⟩ := M.bind_ok k
    have k1 := (M.liftR_ok k1).1
    rw [ite_eq_left rfl] at k1
    have k2 := (M.pure_ok k2).1
    simp only [List.cons.injEq, and_true] at k2
    exact ⟨_, ks, k2.symm, option_spec h1 k1 hk⟩
  cases hco : contentOf "option" cs.isEmpty t with
  | some c =>
    rw [hco] at h fin
    obtain ⟨ks, m, k1, k2⟩ := M.bind_ok h
    exact fin ks m (M.pure_ok k1).1.symm k2
  | none =>
    rw [hco] at h fin
    obtain ⟨s1, m, k1, k2⟩ := M.bind_ok h
    obtain ⟨ks, m1, k3, k4⟩ := M.bind_ok k2
    simp only [childSel, show ("option" = "select") = False from by decide, ite_false] at k3
    exact fin ks m1 ⟨s1, _, _, (M.liftR_ok k1).1, k3⟩ k4

/-- **A `svelte:element` whose name is `option`, in its place.** -/
theorem option_rendered_dynamic {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)}
    {sc : Scope V} {ns ns' : Ns} {te : Js} {items : List BItem} {cs : List BNode} {as : List (Str × Str)}
    {ls : List Unit} {ks : List (DNode Unit)} {l l' : Calls V}
    (h : bNode P S Mk (bRender P S Mk n) sel sc (.dynamic ns te items cs) l =
      (.ok (blk1 Mk .dynSome [.element ns' "option".toList as ls ks]), l')) :
    ∃ v t, S.srv.eval sc te = .ok v ∧ S.srv.string? v = some t ∧ normTag (creationNs ns t) t = "option" ∧
      OptionOf P S Mk n sel sc (creationNs ns t) true items cs as ks := by
  simp only [bNode] at h
  obtain ⟨v, l1, h0, h⟩ := M.bind_ok h
  have h0 := (M.liftR_ok h0).1
  split at h
  · cases ht : S.srv.string? v with
    | none => rw [ht] at h; cases (M.liftR_ok h).1
    | some t =>
      rw [ht] at h
      obtain ⟨st, l2, h1, h⟩ := M.bind_ok h
      refine ⟨v, t, h0, ht, ?_⟩
      have fin : ∀ kids m, Shows P S Mk n sel sc cs (contentOf (normTag (creationNs ns t) t) cs.isEmpty st) kids → (do
          let on ← liftR (if normTag (creationNs ns t) t = "option" then optionOn S sc sel st cs else pure false)
          pure (blk1 Mk .dynSome [DNode.element (creationNs ns t) (normTag (creationNs ns t) t).toList
            (dAttrs (addSelected on (dataOf (normTag (creationNs ns t) t) st))) [] kids]) :
            M V (List (DNode Unit))) m = (.ok (blk1 Mk .dynSome [.element ns' "option".toList as ls ks]), l') →
          normTag (creationNs ns t) t = "option" ∧
            OptionOf P S Mk n sel sc (creationNs ns t) true items cs as ks := by
        intro kids m hk k
        obtain ⟨on, m1, k1, k2⟩ := M.bind_ok k
        have k1 := (M.liftR_ok k1).1
        have k2 := (M.pure_ok k2).1
        simp only [blk1, List.cons_append, List.nil_append, List.cons.injEq, DNode.element.injEq, true_and,
          and_true] at k2
        obtain ⟨_, e, e1, _, e2⟩ := k2
        have e : normTag (creationNs ns t) t = "option" := String.toList_inj.mp e
        rw [e] at h1 k1 hk e1
        rw [ite_eq_left rfl] at k1
        rw [← e1, ← e2]
        exact ⟨e, option_spec h1 k1 hk⟩
      cases hco : contentOf (normTag (creationNs ns t) t) cs.isEmpty st with
      | some c =>
        simp only [hco] at h fin
        obtain ⟨kids, m, k1, k2⟩ := M.bind_ok h
        exact fin kids m (M.pure_ok k1).1.symm k2
      | none =>
        simp only [hco] at h fin
        obtain ⟨s1, m, k1, k2⟩ := M.bind_ok h
        obtain ⟨kids, m1, k3, k4⟩ := M.bind_ok k2
        exact fin kids m1 ⟨s1, _, _, (M.liftR_ok k1).1, k3⟩ k4
  · have := (M.pure_ok h).1
    simp [blk1] at this

/-- The element that `bNode` gives for an element has its name. -/
theorem element_name {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)}
    {sc : Scope V} {ns ns' : Ns} {tag : String} {items : List BItem} {cs : List BNode} {nm : Str}
    {as : List (Str × Str)} {ls : List Unit} {ks : List (DNode Unit)} {l l' : Calls V}
    (h : bNode P S Mk (bRender P S Mk n) sel sc (.element ns tag items cs) l =
      (.ok [.element ns' nm as ls ks], l')) : nm = tag.toList := by
  simp only [bNode] at h
  obtain ⟨t, l1, h1, h⟩ := M.bind_ok h
  have fin : ∀ (on : Bool) (kids : List (DNode Unit)) m, (pure [DNode.element ns tag.toList
      (dAttrs (addSelected on (dataOf tag t))) [] kids] : M V (List (DNode Unit))) m =
        (.ok [.element ns' nm as ls ks], l') → nm = tag.toList := by
    intro on kids m k
    have := (M.pure_ok k).1
    simp only [List.cons.injEq, DNode.element.injEq] at this
    exact this.1.2.1.symm
  cases hc : contentOf tag cs.isEmpty t <;> rw [hc] at h
  rotate_left
  · obtain ⟨_, _, _, h⟩ := M.bind_ok h
    obtain ⟨_, _, _, h⟩ := M.bind_ok h
    exact fin _ _ _ h
  · obtain ⟨_, _, _, h⟩ := M.bind_ok h
    obtain ⟨_, _, _, h⟩ := M.bind_ok h
    obtain ⟨_, _, _, h⟩ := M.bind_ok h
    exact fin _ _ _ h

section
variable {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)} {s0 : Scope V}
  {cs0 : List BNode}

mutual
theorem optsN_of_elsN : ∀ x : DNode Unit,
    elsN (Origin P S Mk (Reached P S Mk n sel s0 cs0) sel) false x → optsN (OptionSpec P S Mk n sel s0 cs0) x
  | .element ns nm as ls ks, h => by
    refine ⟨fun hn => ?_, fun hn => optsL_of_elsL ks ?_⟩
    · obtain ⟨m, sel', sc, nd, l, l', h1, h2, h3⟩ := h.1
      cases h2 rfl
      refine ⟨m, sc, nd, h1, ?_⟩
      rcases h3 with ⟨⟨ns', tag, items, cs, rfl⟩, h3⟩ | ⟨⟨ns', te, items, cs, rfl⟩, h3⟩
      · have : tag = "option" := String.toList_inj.mp ((element_name h3).symm.trans hn)
        subst this
        obtain ⟨as', ks', e, h4⟩ := option_rendered h3
        cases e
        exact .inl ⟨_, _, _, rfl, h4⟩
      · subst hn
        obtain ⟨v, t, k1, k2, k3, k4⟩ := option_rendered_dynamic h3
        exact .inr ⟨_, _, _, _, v, t, rfl, k1, k2, k3, k4⟩
    · have : (nm == "select".toList) = false := by simpa using hn
      have h := h.2
      rwa [this] at h
  | .text _, _ | .comment _, _ | .raw _, _ => trivial
theorem optsL_of_elsL : ∀ xs : List (DNode Unit),
    elsL (Origin P S Mk (Reached P S Mk n sel s0 cs0) sel) false xs → optsL (OptionSpec P S Mk n sel s0 cs0) xs
  | [], _ => trivial
  | x :: xs, h => ⟨optsN_of_elsN x h.1, optsL_of_elsL xs h.2⟩
end
end

/-- The options of a fragment, at any depth in its output. -/
theorem bList_opts {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)} {sc : Scope V}
    {ns : List BNode} {l l' : Calls V} {out : List (DNode Unit)}
    (h : bList P S Mk (bRender P S Mk n) sel sc ns l = (.ok out, l')) :
    optsL (OptionSpec P S Mk n sel sc ns) out := optsL_of_elsL out (bList_elements h)

/-- **The value of an option with a `value` attribute** (html.select.server-compare): that of the attribute,
    not converted to a String. -/
theorem option_value_attr {S : BCtx V} (hS : S.Lawful) {name : String} {a : AVal} {pre post : List BItem}
    {cs : List BNode} {sc : Scope V} {t : Start V} {l l' : Calls V} (hn : name.toLower = "value")
    (h : startTag S .html "option" false (pre ++ .plain (.attr name a) :: post) sc l = (.ok t, l'))
    (h1 : NoKey S .html sc "value" pre) (h2 : NoKey S .html sc "value" post) :
    ∃ w, attrValue S.srv sc a = .ok w ∧ optionVal S sc t.entries cs = .ok (some w) := by
  have hk : keyOf .html name = "value" := hn
  obtain ⟨w, w', e, k1, _, k3, k4⟩ := entry_stays hS h (hk ▸ h1) (hk ▸ h2)
  rw [hk] at k3 k4
  refine ⟨w, k1, ?_⟩
  simp only [mkEntry] at k3
  obtain ⟨o, _, k3⟩ := E.bind_ok k3
  cases E.pure_ok k3
  simp only [optionVal, k4]; rfl

/-! ## bind:value of a select -/

/-- The value `v` that a `select` with the server value `sv` and the start tag `items` compares its options
    with (bind.server.select): `sv`, unless `sv` is undefined and the start tag has a `defaultValue`
    attribute, whose value it is then. -/
def SelectValue (S : BCtx V) (sc : Scope V) (items : List BItem) (sv v : V) : Prop :=
  (S.isUndefined sv = false → v = sv) ∧
    (NoKey S .html sc "defaultvalue" items → v = sv) ∧
    (S.isUndefined sv = true → ∀ pre post d a, items = pre ++ .plain (.attr d a) :: post →
      d.toLower = "defaultvalue" → NoKey S .html sc "defaultvalue" pre →
      NoKey S .html sc "defaultvalue" post → attrValue S.srv sc a = .ok v)

/-- **`bind:value` on a `select`** (bind.server.select, bind.server.spread): the element has no `value`
    attribute, whatever spread attributes it has, and every option in its content comes from an `option` of
    the source that is rendered in the scope `s` of the children, at any depth, and has the `selected`
    attribute exactly when the start tag of that option gives it or its value matches the server value (or the
    `defaultValue`, when the server value is undefined), by html.select.server-compare. `multiple` is
    whether the markup has the attribute `multiple`. The content `ks` stands between the tags
    (`dStripL` leaves out special elements such as `svelte:head`, which have no place in the body). -/
theorem server_select {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V}
    {b : BExpr} {pre post : List BItem} {cs : List BNode} {body head : Str} {l l' : Calls V}
    (hp : NoBind .html "value" post)
    (hn : ∀ name b', .bind name b' ∈ pre ++ .bind "value" b :: post → ¬ contentName "select" name)
    (h : bssr P S Mk (n + 1) sc [.element .html "select" (pre ++ .bind "value" b :: post) cs] l =
      (.ok (body, head), l')) :
    ∃ sv v multiple as s, ∃ ks : List (DNode Unit), bFragScope S sc cs = .ok s ∧ ServerValue S sc b sv ∧ SelectValue S sc (pre ++ .bind "value" b :: post) sv v ∧
      body = wrap Mk "select" as (serList (dStripL ks)) ∧ attrIs as "value" none ∧
      (multiple = true ↔ hasAttr as "multiple") ∧ optsL (OptionSpec P S Mk n (some ⟨v, multiple⟩) s cs) ks := by
  obtain ⟨t, l1, ks, h1, h2, h3⟩ := page_ok not_special.2.2 (by decide) h
  obtain ⟨acc, acc', m1, m2, k1, k2⟩ := bound_stays hS h1 hp
  obtain ⟨sv, e, q1, q2, q3, q4⟩ := bindStep_attr hS
    (by have : "value" ∉ serverNo := by decide
        simp [contributes, this]) (by decide) (by decide) k1
  rw [keyOf_facts.1] at q2 q3
  simp only [notBool_value, Bool.false_and, Bool.false_eq_true, ite_false] at q2
  have hval : e.val = sv := (mkEntry_ok q2 id).2.1
  have hfind := k2 e q4 q3
  rw [page_markup _ _ _ _ (by decide) (by decide) (by decide)] at h3
  -- the content is not given by a binding: only its children
  have hcont : contentOf "select" cs.isEmpty t = none := by
    have := (steps_adds hS _ h1).2 fun name b' hb => by
      have := hn name b' hb
      rw [← contentName_iff] at this
      simpa using this
    simp [contentOf, this]
  have hsel : ∀ v, selVal S t.entries = some v →
      childSel S "select" t none = some ⟨v, (dataOf "select" t).attrs.any (·.1 == "multiple")⟩ := by
    intro v hv; simp [childSel, hv]
  obtain ⟨v, hv⟩ : ∃ v, selVal S t.entries = some v := by
    simp only [selVal, hfind]; cases findE "defaultvalue" t.entries <;> exact ⟨_, rfl⟩
  rw [hsel v hv, hcont] at h2
  obtain ⟨s, m, m', hs, r⟩ := h2
  refine ⟨sv, v, (dataOf "select" t).attrs.any (·.1 == "multiple"), _, s, ks, hs, q1, ?_, h3, ?_, ?_, ?_⟩
  · refine ⟨fun hu => ?_, fun hk => ?_, ?_⟩
    · rw [← hval] at hu ⊢
      simp only [selVal, hfind] at hv
      cases hd : findE "defaultvalue" t.entries with
      | none => rw [hd] at hv; cases hv; rfl
      | some d => rw [hd] at hv; simp only [hu, Bool.false_eq_true, ite_false] at hv; cases hv; rfl
    · have hnone : findE "defaultvalue" t.entries = none := by
        rw [(steps_adds hS _ h1).1.same]
        · rfl
        · rintro x ⟨i, hi, ha⟩ hx; rw [hx] at ha; exact hk i hi _ ha
      simp only [selVal, hfind, hnone, hval] at hv
      cases hv; rfl
    · intro hu pre' post' d a hi hd hk1 hk2
      rw [hi] at h1
      have hkey : keyOf .html d = "defaultvalue" := hd
      obtain ⟨dv, w', e', r1, _, r3, r4⟩ := entry_stays hS h1 (hkey ▸ hk1) (hkey ▸ hk2)
      rw [hkey] at r4 r3
      simp only [selVal, hfind, r4, hval, hu, ite_true] at hv
      simp only [mkEntry] at r3
      obtain ⟨o, _, r3⟩ := E.bind_ok r3
      cases E.pure_ok r3
      cases hv; exact r1
  · rw [attrIs, lookup_dAttrs _ "value" (by decide) (by decide)]
    have : (dataOf "select" t).attrs.lookup "value" = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp'
      simpa using fun hh : "value" = p.1 => no_value_attr (.inl rfl) t p hp' hh.symm
    rw [this]
  · rw [hasAttr_dAttrs _ _ (by decide) (by decide)]
  · exact bList_opts r

end SvelteSSR.Pkg11Bindings04
