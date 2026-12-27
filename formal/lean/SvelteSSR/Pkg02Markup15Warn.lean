/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: the state of an adopted element, and the warnings of a hydration in
  development mode.

  * `input_defaults`, `input_keeps`, `textarea_text` (attr.runtime.hydration-remove-defaults);
  * `Meets`: which node of a template is hydrated at which node of the DOM, and which comments apply to it or to a node
    around it; `adopted_iff`: the elements and HTML tags that hydration records are exactly these;
  * `src_warning` (attr.runtime.hydration-src-warning), `html_warning`, `ignored_silent` (markup.ignore.runtime).
-/
import SvelteSSR.Pkg02Markup15Hydrate

namespace SvelteSSR.Pkg02Markup15

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.Pkg11Bindings05 (Sane strip strip_spec El HLaws JsOps)
open SvelteStatic (isJsWhitespace isIgnoreComment)
open SvelteStatic.Pkg02Markup05 (Ignoring)

set_option autoImplicit false

variable {V : Type}

/-! ## The default value and checkedness -/

/-- The JavaScript operations that `strip_spec` asks for; this package uses none of them. -/
def noOps : JsOps Unit :=
  { strictEq := fun _ _ => true, same := fun _ _ => true, sameValueZero := fun _ _ => true, nullish := fun _ => true,
    toBool := fun _ => false, str := fun _ => (), bool := fun _ => (), null := (), undef := (), toNumber := fun _ => (),
    arr := fun _ => (), includes := fun _ _ => false, isObject := fun _ => false, exotic := fun _ => none,
    method := fun _ _ => none, primString := fun _ => none }

theorem hostLaws {S : MCtx V} (L : Laws S) : HLaws noOps S.host := ⟨L.san_idem, fun _ _ _ => rfl⟩

theorem born_sane {S : MCtx V} (ns : Ns) (name : Str) (as : List (Str × Str)) (cs : List (DNode Unit)) :
    Sane S.host (born ns name as cs) := by intro s h; cases h

theorem applyV_sane {S : MCtx V} (L : Laws S) {ns : Ns} {tag : String} {st st' : Form} {p : String × V}
    (h : applyV S ns tag st p = .ok st') (hs : Sane S.host st) : Sane S.host st' ∧ st'.type = st.type := by
  have hset : ∀ s, Sane S.host (st.setVal S.host s) ∧ (st.setVal S.host s).type = st.type := by
    intro s
    unfold El.setVal
    split
    · refine ⟨?_, rfl⟩
      intro u hu; cases hu; exact L.san_idem _ _
    · exact ⟨hs, rfl⟩
  unfold applyV at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases E.pure_ok h; exact ⟨hs, rfl⟩)
    | (peel h; cases E.pure_ok h; exact hset _)
    | (peel h; cases E.pure_ok h; exact ⟨hs, rfl⟩)

theorem applyL_sane {S : MCtx V} (L : Laws S) {ns : Ns} {tag : String} : ∀ {ps : List (String × V)} {st st' : Form},
    applyL S ns tag ps st = .ok st' → Sane S.host st → Sane S.host st' ∧ st'.type = st.type
  | [], st, st', h, hs => by cases E.pure_ok h; exact ⟨hs, rfl⟩
  | p :: ps, st, st', h, hs => by
    unfold applyL at h
    obtain ⟨s1, h1, h⟩ := E.bind_ok h
    obtain ⟨a, b⟩ := applyV_sane L h1 hs
    obtain ⟨c, d⟩ := applyL_sane L h a
    exact ⟨c, d.trans b⟩

section element
variable {S : MCtx V} {M : Markers} {runes : Bool}

/-- What hydration of an element that is no `noscript` does: it adopts the element at the cursor. -/
theorem hydN_el {ign : List String} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String} {items : List It}
    {kids : List Nd} {D : List DT} {r : HOut} (hn : isTag "noscript" ns tag = false)
    (h : hydN S M runes ign sc (.el pos ns tag items kids) D = .ok r) :
    ∃ i st ks D' vals srcs st' ks' recs, D = .el i ns (tagName ns tag).toList st ks :: D' ∧
      clientVals S ns tag items sc = .ok vals ∧
      mapR (srcOf S) (vals.filter fun p => keepsServerValue (tagName ns tag).toList p.1.toList) = .ok srcs ∧
      hydForm S ns tag items vals st = .ok st' ∧
      r = ([.el i ns (tagName ns tag).toList st' ks'], D', .el pos ign i st srcs (dirsOf items) :: recs) ∧
      ((isTag "textarea" ns tag = true ∧ recs = []) ∨ (isTag "textarea" ns tag = false ∧
        ∃ q, hydL S M runes ign [] sc kids ks = .ok q ∧ q.2.1 = [] ∧ ks' = q.1 ∧ recs = q.2.2)) := by
  have hup : ∀ {α : Type} {x : R V α} {f : α → HR V HOut}, (up x >>= f) = .ok r → ∃ a, x = .ok a ∧ f a = .ok r := by
    intro α x f h
    cases x with
    | error e => cases h
    | ok a => exact ⟨a, rfl, h⟩
  simp only [hydN] at h
  split at h
  · rename_i i ns' name st ks D'
    split at h
    · rename_i hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨vals, hv, h⟩ := hup h
      obtain ⟨srcs, hsr, h⟩ := hup h
      obtain ⟨st', hst, h⟩ := hup h
      cases hta : isTag "textarea" ns' tag with
      | true =>
        simp only [hta, ↓reduceIte] at h
        cases E.pure_ok h
        exact ⟨i, st, ks, D', vals, srcs, st', ks, [], rfl, hv, hsr, hst, rfl, .inl ⟨rfl, rfl⟩⟩
      | false =>
        simp only [hta, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨q, hq, h⟩ := E.bind_ok h
        split at h
        · rename_i he
          cases E.pure_ok h
          exact ⟨i, st, ks, D', vals, srcs, st', q.1, q.2.2, rfl, hv, hsr, hst, rfl,
            .inr ⟨rfl, q, hq, List.isEmpty_iff.mp he, rfl, rfl⟩⟩
        · cases h
    · cases h
  · cases h

/-- The start tag gives the attribute `value` (or `checked`, if `c`) an expression or several chunks, or has a spread
    attribute. -/
def Controlled (ns : Ns) (c : Bool) (items : List It) : Prop :=
  (∃ n v, .attr n v ∈ items ∧ isDyn v = true ∧ (srvName ns n = "value" ∨ (c = true ∧ srvName ns n = "checked"))) ∨
    ∃ e, .spread e ∈ items

theorem controls_iff {ns : Ns} {c : Bool} {items : List It} :
    items.any (controls ns c) = true ↔ Controlled ns c items := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | attr n v => exact .inl ⟨n, v, hi, by simpa [controls] using h⟩
    | spread e => exact .inr ⟨e, hi⟩
    | dir d => cases h
  · rintro (⟨n, v, hi, h⟩ | ⟨e, hi⟩)
    · exact ⟨_, hi, by simpa [controls] using h⟩
    · exact ⟨_, hi, rfl⟩

/-- The start tag, or its merged object, has `defaultValue` or `defaultChecked`. -/
def Defaulted (items : List It) (vals : List (String × V)) : Prop :=
  (∃ n v, .attr n v ∈ items ∧ dflt n ≠ none) ∨ ((∃ e, .spread e ∈ items) ∧ ∃ p ∈ vals, dfltKey p.1 ≠ none)

theorem hasDefault_iff {items : List It} {vals : List (String × V)} :
    hasDefault items vals = true ↔ Defaulted items vals := by
  unfold hasDefault Defaulted
  rw [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨⟨i, hi, h⟩, p, hp, h'⟩)
    · cases i with
      | attr n v => exact .inl ⟨n, v, hi, by simpa [← Option.isSome_iff_ne_none] using h⟩
      | spread e => cases h
      | dir d => cases h
    · cases i with
      | attr n v => cases h
      | dir d => cases h
      | spread e => exact .inr ⟨⟨e, hi⟩, p, hp, by simpa [← Option.isSome_iff_ne_none] using h'⟩
  · rintro (⟨n, v, hi, h⟩ | ⟨⟨e, hi⟩, p, hp, h'⟩)
    · exact .inl ⟨_, hi, by simpa [← Option.isSome_iff_ne_none] using h⟩
    · exact .inr ⟨⟨_, hi, rfl⟩, p, hp, by simpa [← Option.isSome_iff_ne_none] using h'⟩

/-- **The default value of a hydrated input** (attr.runtime.hydration-remove-defaults): let an `input` element without
    `defaultValue` and `defaultChecked` have a `value` or `checked` attribute whose value is an expression or has several
    chunks, or a spread attribute (`Controlled`). When it has been hydrated, from the state `st` that it had to the state
    `st1` after its attributes were applied, it has no `checked` content attribute, and no `value` content attribute
    unless its `value` property reflects it; and its `value` and `checked` properties are those of `st1`. -/
theorem input_defaults (L : Laws S) {ign : List String} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String}
    {items : List It} {kids : List Nd} {i : Nat} {ns' : Ns} {name : Str} {st : Form} {ks D : List DT} {r : HOut}
    {vals : List (String × V)} (hi : isTag "input" ns tag = true) (hc : Controlled (caseNs ns tag) true items)
    (hv : clientVals S ns tag items sc = .ok vals) (hd : ¬ Defaulted items vals) (hs : Sane S.host st)
    (h : hydN S M runes ign sc (.el pos ns tag items kids) (.el i ns' name st ks :: D) = .ok r) :
    ∃ st1 st' ks', applyL S ns tag vals st = .ok st1 ∧ r.1 = [.el i ns' name st' ks'] ∧
      st'.attr "checked" = none ∧
      st'.attr "value" = (if st1.ownValue then none else if (st1.attr "value").isSome then some (st1.val S.host) else none) ∧
      st'.val S.host = st1.val S.host ∧ st'.checkedness = st1.checkedness ∧ st'.type = st.type := by
  obtain ⟨i', _, _, _, vals', srcs, st', ks', recs, he, hv', _, hst, rfl, _⟩ := hydN_el (isTag_ne hi (by decide)) h
  cases he
  rw [hv] at hv'; cases hv'
  unfold hydForm at hst
  obtain ⟨st1, h1, hst⟩ := E.bind_ok hst
  have hdrop : dropsAttrs ns tag items vals = true := by
    unfold dropsAttrs
    rw [hi, controls_iff.mpr hc, Bool.true_and, Bool.and_true, Bool.not_eq_true', ← Bool.not_eq_true, hasDefault_iff]
    exact hd
  rw [ite_eq_left hdrop] at hst
  cases E.pure_ok hst
  obtain ⟨h2, h3⟩ := applyL_sane L h1 hs
  obtain ⟨a, b, c, d, e⟩ := strip_spec noOps S.host (hostLaws L) st1 h2
  exact ⟨st1, _, ks', h1, rfl, a, b, c, d, e.trans h3⟩

/-- **Otherwise the attributes stay** (attr.runtime.hydration-remove-defaults): a `checked` attribute without a value, for
    example, is static, so it does not make an input `Controlled`; the state after hydration is the one after the
    dynamic attributes were applied. -/
theorem input_keeps {ign : List String} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String}
    {items : List It} {kids : List Nd} {i : Nat} {ns' : Ns} {name : Str} {st : Form} {ks D : List DT} {r : HOut}
    {vals : List (String × V)} (hi : isTag "input" ns tag = true)
    (hv : clientVals S ns tag items sc = .ok vals) (hd : ¬ Controlled (caseNs ns tag) true items ∨ Defaulted items vals)
    (h : hydN S M runes ign sc (.el pos ns tag items kids) (.el i ns' name st ks :: D) = .ok r) :
    ∃ st1 ks', applyL S ns tag vals st = .ok st1 ∧ r.1 = [.el i ns' name st1 ks'] := by
  obtain ⟨i', _, _, _, vals', srcs, st', ks', recs, he, hv', _, hst, rfl, _⟩ := hydN_el (isTag_ne hi (by decide)) h
  cases he
  rw [hv] at hv'; cases hv'
  unfold hydForm at hst
  obtain ⟨st1, h1, hst⟩ := E.bind_ok hst
  have hdrop : ¬ dropsAttrs ns tag items vals = true := by
    unfold dropsAttrs
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hasDefault_iff, controls_iff]
    rintro ⟨⟨_, a⟩, b⟩
    exact hd.elim (fun e => e b) (fun e => a e)
  have hta : ¬ dropsText ns tag items = true := by simp [dropsText, isTag_ne hi (show "input" ≠ "textarea" by decide)]
  rw [ite_eq_right hdrop, ite_eq_right hta] at hst
  cases E.pure_ok hst
  exact ⟨st', ks', h1, rfl⟩

/-- **The child text of a hydrated textarea** (attr.runtime.hydration-remove-defaults): it is removed if the element has a
    `value` attribute whose value is not text-only, or a spread attribute, and stays otherwise; the `value` property is
    the one after the attributes were applied. -/
theorem textarea_text (L : Laws S) {ign : List String} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String}
    {items : List It} {kids : List Nd} {i : Nat} {ns' : Ns} {name : Str} {st : Form} {ks D : List DT} {r : HOut}
    (hi : isTag "textarea" ns tag = true) (hs : Sane S.host st) (hty : st.type = "textarea")
    (h : hydN S M runes ign sc (.el pos ns tag items kids) (.el i ns' name st ks :: D) = .ok r) :
    ∃ vals st1 st' ks', clientVals S ns tag items sc = .ok vals ∧ applyL S ns tag vals st = .ok st1 ∧
      r.1 = [.el i ns' name st' ks'] ∧ st'.val S.host = st1.val S.host ∧ st'.attrs = st1.attrs ∧
      (Controlled (caseNs ns tag) false items → st'.content = .dom []) ∧ (¬ Controlled (caseNs ns tag) false items → st'.content = st1.content) := by
  obtain ⟨i', _, _, _, vals, srcs, st', ks', recs, he, hv, _, hst, rfl, _⟩ := hydN_el (isTag_ne hi (by decide)) h
  cases he
  unfold hydForm at hst
  obtain ⟨st1, h1, hst⟩ := E.bind_ok hst
  have hdrop : ¬ dropsAttrs ns tag items vals = true := by
    simp [dropsAttrs, isTag_ne hi (show "textarea" ≠ "input" by decide)]
  rw [ite_eq_right hdrop] at hst
  have hty1 : st1.type = "textarea" := (applyL_sane L h1 hs).2.trans hty
  have how : st1.ownValue = true := by unfold El.ownValue; rw [hty1]; decide
  have hiff : dropsText ns tag items = true ↔ Controlled (caseNs ns tag) false items := by
    unfold dropsText; rw [hi, Bool.true_and, controls_iff]
  by_cases hc : Controlled (caseNs ns tag) false items
  · rw [ite_eq_left (hiff.mpr hc)] at hst
    cases E.pure_ok hst
    refine ⟨vals, st1, _, ks', hv, h1, rfl, ?_, rfl, fun _ => rfl, fun e => absurd hc e⟩
    have : (dropText S st1).ownValue = true := how
    generalize hw : st1.val S.host = w
    unfold El.val; rw [ite_eq_left this]; simp [dropText, hw]
  · rw [ite_eq_right (fun e => hc (hiff.mp e))] at hst
    cases E.pure_ok hst
    exact ⟨vals, st', st', ks', hv, h1, rfl, rfl, rfl, fun e => absurd e hc, fun _ => rfl⟩
end element

/-! ## Which node is hydrated where -/

section meets
variable (S : MCtx V) (M : Markers) (runes : Bool) (sc : Scope V)

/-- The fragment `ns` of the node `n` that is hydrated over `E` when `n` is hydrated at `D`: the content of an element
    that is no `noscript` and no `textarea`, and the chosen branch of an `{#if}` block. -/
inductive Sub : Nd → List DT → List Nd → List DT → Prop
  | el {pos i : Nat} {ns ns' : Ns} {tag : String} {items : List It} {kids : List Nd} {name : Str} {st : Form}
      {ks D : List DT} : isTag "noscript" ns tag = false → isTag "textarea" ns tag = false →
      Sub (.el pos ns tag items kids) (.el i ns' name st ks :: D) kids ks
  | yes {t : Js} {a b : List Nd} {c : Str} {D : List DT} {v : V} : S.srv.eval sc t = .ok v → S.srv.truthy v = true →
      Sub (.ifb t a b) (.comment c :: D) a D
  | no {t : Js} {a b : List Nd} {c : Str} {D : List DT} {v : V} : S.srv.eval sc t = .ok v → S.srv.truthy v = false →
      Sub (.ifb t a b) (.comment c :: D) b D

/-- **The comments that apply to a node** (sec-svelte-ignore, sec-svelte-ignore-scope): `Meets out own ns D cs n X` says
    that `n` is in the fragment `ns`, at any depth, and is hydrated at the cursor `X` when `ns` is hydrated at the cursor
    `D`; `cs` are the data of the comments that apply to `n` or to a node around it: `out`, those of the nodes around
    `ns`; `own`, those before `ns`; and those in `ns`. A comment applies to the first node after it that is neither a
    comment nor a text; an expression tag of a text run is such a node (`past`). -/
inductive Meets : List String → List String → List Nd → List DT → List String → Nd → List DT → Prop
  | comment {out own cs : List String} {d : String} {ns : List Nd} {D X : List DT} {n : Nd} :
      Meets out (own ++ [d]) ns D cs n X → Meets out own (.comment d :: ns) D cs n X
  | text {out own cs : List String} {ps : List TPart} {s : String} {ns : List Nd} {D X : List DT} {n : Nd} :
      textRun S.srv sc ps = .ok s → Meets out (past ps own) ns (takeText s D).2 cs n X → Meets out own (.text ps :: ns) D cs n X
  | here {out own : List String} {ns : List Nd} {D : List DT} {n : Nd} : n.trivia = false →
      Meets out own (n :: ns) D (out ++ own) n D
  | inside {out own cs : List String} {ns ms : List Nd} {D E X : List DT} {n m : Nd} : Sub S sc m D ms E →
      Meets (out ++ own) [] ms E cs n X → Meets out own (m :: ns) D cs n X
  | later {out own cs : List String} {ns : List Nd} {D X : List DT} {n m : Nd} {r : HOut} : m.trivia = false →
      hydN S M runes (codesL runes (out ++ own)) sc m D = .ok r → Meets out [] ns r.2.1 cs n X →
      Meets out own (m :: ns) D cs n X

/-- What hydration records of the node `n` at the cursor. -/
inductive Records (cs : List String) : Nd → List DT → Adopted → Prop
  | el {pos i : Nat} {ns ns' : Ns} {tag : String} {items : List It} {kids : List Nd} {name : Str} {st : Form}
      {ks D : List DT} {vals : List (String × V)} {srcs : List (String × String)} :
      isTag "noscript" ns tag = false → clientVals S ns tag items sc = .ok vals →
      mapR (srcOf S) (vals.filter fun p => keepsServerValue (tagName ns tag).toList p.1.toList) = .ok srcs →
      Records cs (.el pos ns tag items kids) (.el i ns' name st ks :: D) (.el pos (codesL runes cs) i st srcs (dirsOf items))
  | html {pos : Nat} {e : Js} {c : Str} {D : List DT} {v : V} {s : String} : S.srv.eval sc e = .ok v →
      S.srv.text v = .ok s →
      Records cs (.html pos e) (.comment c :: D) (.html pos (codesL runes cs) (rawOf D).1 s)
end meets

section adopted
variable {S : MCtx V} {M : Markers} {runes : Bool} {sc : Scope V}

theorem codesL_append (a b : List String) : codesL runes (a ++ b) = codesL runes a ++ codesL runes b := by
  simp [codesL]

theorem codesL_past (ps : List TPart) (own : List String) : past ps (codesL runes own) = codesL runes (past ps own) := by
  unfold past; split <;> rfl

theorem Sub.lt {n : Nd} {D E : List DT} {ms : List Nd} (h : Sub S sc n D ms E) : sizeOf ms < sizeOf n := by
  cases h <;> simp only [Nd.el.sizeOf_spec, Nd.ifb.sizeOf_spec] <;> omega

theorem up_ok {α β : Type} {x : R V α} {f : α → HR V β} {r : β} (h : (up x >>= f) = .ok r) :
    ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem closeB_nomis {D D' : List DT} (h : (closeB M D : HR V _) = .ok D') : ∃ a b, D = .comment a :: .comment b :: D' := by
  unfold closeB at h
  split at h
  · split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h
  · cases h

/-- The records of one node: its own, and those of the fragment in it. -/
theorem node_records {cs : List String} {m : Nd} {D : List DT} {r : HOut} {a : Adopted} (hm : m.trivia = false)
    (h : hydN S M runes (codesL runes cs) sc m D = .ok r) :
    a ∈ r.2.2 ↔ Records S runes sc cs m D a ∨ ∃ ms E q, Sub S sc m D ms E ∧
      hydL S M runes (codesL runes cs) [] sc ms E = .ok q ∧ a ∈ q.2.2 := by
  cases m with
  | text _ => cases hm
  | comment _ => cases hm
  | html pos e =>
    simp only [hydN] at h
    obtain ⟨v, hv, h⟩ := up_ok h
    obtain ⟨s, hs, h⟩ := up_ok h
    split at h
    · split at h
      · obtain ⟨D', _, h⟩ := E.bind_ok h
        cases E.pure_ok h
        rw [List.mem_singleton]
        constructor
        · rintro rfl; exact .inl (.html hv hs)
        · rintro (h | ⟨_, _, _, h, _⟩)
          · cases h with
            | html hv' hs' => rw [hv] at hv'; cases hv'; rw [hs] at hs'; cases hs'; rfl
          · cases h
      · cases h
    · cases h
  | ifb t x y =>
    simp only [hydN] at h
    obtain ⟨v, hv, h⟩ := up_ok h
    split at h
    · split at h
      · rename_i htr
        split at h
        · obtain ⟨q, hq, h⟩ := E.bind_ok h
          obtain ⟨D', _, h⟩ := E.bind_ok h
          cases E.pure_ok h
          constructor
          · intro ha; exact .inr ⟨_, _, q, .yes hv htr, hq, ha⟩
          · rintro (h | ⟨_, _, q', h, hq', ha⟩)
            · cases h
            · cases h with
              | yes _ _ => rw [hq] at hq'; cases hq'; exact ha
              | no hv' hf => rw [hv] at hv'; cases hv'; rw [htr] at hf; cases hf
        · cases h
      · rename_i htr
        rw [Bool.not_eq_true] at htr
        split at h
        · obtain ⟨q, hq, h⟩ := E.bind_ok h
          obtain ⟨D', _, h⟩ := E.bind_ok h
          cases E.pure_ok h
          constructor
          · intro ha; exact .inr ⟨_, _, q, .no hv htr, hq, ha⟩
          · rintro (h | ⟨_, _, q', h, hq', ha⟩)
            · cases h
            · cases h with
              | no _ _ => rw [hq] at hq'; cases hq'; exact ha
              | yes hv' hf => rw [hv] at hv'; cases hv'; rw [htr] at hf; cases hf
        · cases h
    · cases h
  | el pos ns tag items kids =>
    cases hn : isTag "noscript" ns tag with
    | true =>
      have : r.2.2 = [] := by
        simp only [hydN] at h
        split at h
        · split at h
          · try simp only [hn, ↓reduceIte] at h
            cases h; rfl
          · cases h
        · cases h
      rw [this]
      constructor
      · intro h; cases h
      · rintro (h | ⟨_, _, _, h, _⟩)
        · cases h with | el h' _ _ => rw [hn] at h'; cases h'
        · cases h with | el h' _ => rw [hn] at h'; cases h'
    | false =>
      obtain ⟨i, st, ks, D', vals, srcs, st', ks', recs, rfl, hv, hsr, _, rfl, hk⟩ := hydN_el hn h
      show a ∈ _ :: recs ↔ _
      rw [List.mem_cons]
      have own : a = .el pos (codesL runes cs) i st srcs (dirsOf items) ↔
          Records S runes sc cs (.el pos ns tag items kids) (.el i ns (tagName ns tag).toList st ks :: D') a := by
        constructor
        · rintro rfl; exact .el hn hv hsr
        · intro h
          cases h with
          | el _ hv' hsr' => rw [hv] at hv'; cases hv'; rw [hsr] at hsr'; cases hsr'; rfl
      rw [own]
      apply or_congr Iff.rfl
      rcases hk with ⟨hta, rfl⟩ | ⟨hta, q, hq, _, _, rfl⟩
      · constructor
        · intro h; cases h
        · rintro ⟨_, _, _, h, _⟩; cases h with | el _ h => rw [hta] at h; cases h
      · constructor
        · intro ha; exact ⟨_, _, q, .el hn hta, hq, ha⟩
        · rintro ⟨_, _, q', h, hq', ha⟩
          cases h with | el _ _ => rw [hq] at hq'; cases hq'; exact ha

/-- **What hydration records**: exactly the elements (other than `noscript`) and HTML tags of the template that it meets
    in the DOM, each with the codes of the comments that apply to it or to a node around it (markup.ignore.runtime). -/
theorem adopted_iff {a : Adopted} : ∀ {ns : List Nd} {out own : List String} {D : List DT} {r : HOut},
    hydL S M runes (codesL runes out) (codesL runes own) sc ns D = .ok r →
    (a ∈ r.2.2 ↔ ∃ cs n X, Meets S M runes sc out own ns D cs n X ∧ Records S runes sc cs n X a)
  | [], out, own, D, r, h => by
    simp only [hydL] at h; cases h
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, h, _⟩; cases h
  | .comment d :: ns, out, own, D, r, h => by
    simp only [hydL] at h
    have hc : codesL runes own ++ codesOf runes d = codesL runes (own ++ [d]) := by simp [codesL]
    rw [hc] at h
    rw [adopted_iff h]
    constructor
    · rintro ⟨cs, n, X, h1, h2⟩; exact ⟨cs, n, X, .comment h1, h2⟩
    · rintro ⟨cs, n, X, h1, h2⟩
      cases h1 with
      | comment h1 => exact ⟨cs, n, X, h1, h2⟩
      | here h => cases h
      | inside h _ => cases h
      | later h _ _ => cases h
  | .text ps :: ns, out, own, D, r, h => by
    rw [hydL_text, codesL_past] at h
    obtain ⟨s, hs, h⟩ := up_ok h
    obtain ⟨q, hq, h⟩ := E.bind_ok h
    cases E.pure_ok h
    show a ∈ q.2.2 ↔ _
    rw [adopted_iff hq]
    constructor
    · rintro ⟨cs, n, X, h1, h2⟩; exact ⟨cs, n, X, .text hs h1, h2⟩
    · rintro ⟨cs, n, X, h1, h2⟩
      cases h1 with
      | text hs' h1 => rw [hs] at hs'; cases hs'; exact ⟨cs, n, X, h1, h2⟩
      | here h => cases h
      | inside h _ => cases h
      | later h _ _ => cases h
  | .html pos e :: ns, out, own, D, r, h => step rfl h
  | .el pos ns' tag items kids :: ns, out, own, D, r, h => step rfl h
  | .ifb t x y :: ns, out, own, D, r, h => step rfl h
termination_by ns => sizeOf ns
where
  step {m : Nd} {ns : List Nd} {out own : List String} {D : List DT} {r : HOut} (hm : m.trivia = false)
      (h : hydL S M runes (codesL runes out) (codesL runes own) sc (m :: ns) D = .ok r) :
      (a ∈ r.2.2 ↔ ∃ cs n X, Meets S M runes sc out own (m :: ns) D cs n X ∧ Records S runes sc cs n X a) := by
    have hpos : 0 < sizeOf m := by cases m <;> simp <;> omega
    rw [hydL_cons hm, ← codesL_append] at h
    obtain ⟨r0, h0, h⟩ := E.bind_ok h
    obtain ⟨q, hq, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rw [List.mem_append, node_records hm h0, adopted_iff (own := []) hq]
    constructor
    · rintro ((h | ⟨ms, E, q', h1, h2, h3⟩) | ⟨cs, n, X, h1, h2⟩)
      · exact ⟨_, _, _, .here hm, h⟩
      · have := h1.lt
        obtain ⟨cs, n, X, h4, h5⟩ := (adopted_iff (own := []) h2).mp h3
        exact ⟨cs, n, X, .inside h1 h4, h5⟩
      · exact ⟨cs, n, X, .later hm h0 h1, h2⟩
    · rintro ⟨cs, n, X, h1, h2⟩
      cases h1 with
      | comment _ => cases hm
      | text _ _ => cases hm
      | here _ => exact .inl (.inl h2)
      | @inside _ _ _ _ ms _ E' _ _ _ h1 h3 =>
        have := h1.lt
        -- the fragment was hydrated, since its node was
        obtain ⟨q', hq'⟩ : ∃ q', hydL S M runes (codesL runes (out ++ own)) [] sc ms E' = .ok q' := by
          cases h1 with
          | el hn hta =>
            obtain ⟨_, _, _, _, _, _, _, _, _, he, _, _, _, _, hk⟩ := hydN_el hn h0
            cases he
            rcases hk with ⟨hk, _⟩ | ⟨_, q, hq, _⟩
            · rw [hta] at hk; cases hk
            · exact ⟨q, hq⟩
          | yes hv ht =>
            simp only [hydN] at h0
            obtain ⟨v', hv', h0⟩ := up_ok h0
            rw [hv] at hv'; cases hv'
            simp only [ht, ↓reduceIte] at h0
            split at h0
            · obtain ⟨q, hq, _⟩ := E.bind_ok h0; exact ⟨q, hq⟩
            · cases h0
          | no hv ht =>
            simp only [hydN] at h0
            obtain ⟨v', hv', h0⟩ := up_ok h0
            rw [hv] at hv'; cases hv'
            simp only [ht, Bool.false_eq_true, ↓reduceIte] at h0
            split at h0
            · obtain ⟨q, hq, _⟩ := E.bind_ok h0; exact ⟨q, hq⟩
            · cases h0
        exact .inl (.inr ⟨ms, E', q', h1, hq', (adopted_iff (own := []) hq').mpr ⟨cs, n, X, h3, h2⟩⟩)
      | later _ h3 h1 => rw [h0] at h3; cases h3; exact .inr ⟨cs, n, X, h1, h2⟩
  termination_by sizeOf m + sizeOf ns
end adopted

/-! ## The warnings -/

/-- Two Strings are the same URL (attr.runtime.hydration-src-warning): they are equal, or both resolve against the
    document base URL, to the same URL. -/
def SameUrl (S : MCtx V) (a b : String) : Prop := a = b ∨ ∃ u, S.resolve a = some u ∧ S.resolve b = some u

/-- The server value `a` and the client value `s` of the attribute `k` differ: for a `srcset`, unless the candidates are,
    one by one, the same URL with the same descriptors; for another attribute, unless they are the same URL. -/
def Differs (S : MCtx V) (k a s : String) : Prop :=
  if k = "srcset" then ¬ Pairs (fun x y => SameUrl S x.1 y.1 ∧ x.2 = y.2) (candidates a) (candidates s)
  else ¬ SameUrl S a s

theorem sameUrl_iff {S : MCtx V} {a b : String} : sameUrl S a b = true ↔ SameUrl S a b := by
  unfold sameUrl SameUrl
  rw [Bool.or_eq_true, beq_iff_eq]
  apply or_congr Iff.rfl
  cases S.resolve a with
  | none => simp
  | some x => cases S.resolve b with
    | none => simp
    | some y =>
      show (x == y) = true ↔ _
      rw [beq_iff_eq]
      constructor
      · rintro rfl; exact ⟨x, rfl, rfl⟩
      · rintro ⟨u, h1, h2⟩; cases h1; cases h2; rfl

theorem sameCands_iff {S : MCtx V} : ∀ {l m : List (String × List String)},
    sameCands S l m = true ↔ Pairs (fun x y => SameUrl S x.1 y.1 ∧ x.2 = y.2) l m
  | [], [] => ⟨fun _ => .nil, fun _ => rfl⟩
  | [], _ :: _ => ⟨nofun, nofun⟩
  | _ :: _, [] => ⟨nofun, nofun⟩
  | a :: l, b :: m => by
    simp only [sameCands, Bool.and_eq_true, sameUrl_iff, beq_iff_eq, sameCands_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact .cons h1 h2
    · intro h; cases h with | cons h1 h2 => exact ⟨h1, h2⟩

theorem changed_iff {S : MCtx V} {k a s : String} : changed S k a s = true ↔ Differs S k a s := by
  unfold changed Differs
  by_cases h : k = "srcset"
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true']
    rw [← Bool.not_eq_true, sameCands_iff]
  · have h' : (k == "srcset") = false := by simpa using h
    simp only [h', Bool.false_eq_true, ↓reduceIte, h, Bool.not_eq_true']
    rw [← Bool.not_eq_true, sameUrl_iff]

theorem codesOf_iff {runes : Bool} {d code : String} (hc : code ∈ SvelteStatic.warningCodes) :
    code ∈ codesOf runes d ↔ Ignoring runes d code := by
  rw [← SvelteStatic.Pkg02Markup05.namesB_iff runes hc]
  unfold codesOf SvelteStatic.Pkg02Markup05.namesB
  cases isIgnoreComment d <;> simp

theorem codesL_iff {runes : Bool} {cs : List String} {code : String} (hc : code ∈ SvelteStatic.warningCodes) :
    code ∈ codesL runes cs ↔ ∃ d ∈ cs, Ignoring runes d code := by
  simp only [codesL, List.mem_flatMap, codesOf_iff hc]

theorem attribute_code : attributeChanged ∈ SvelteStatic.warningCodes := by decide
theorem codes_ne : attributeChanged ≠ htmlChanged := by decide
theorem html_code : htmlChanged ∈ SvelteStatic.warningCodes := by decide

section warnings
variable {S : MCtx V} {M : Markers} {runes : Bool} {sc : Scope V}

theorem hydrate_ok {ns : List Nd} {D D' : List DT} {recs : List Adopted} (h : hydrate S M runes sc ns D = .ok (D', recs)) :
    ∃ r, hydL S M runes (codesL runes []) (codesL runes []) sc ns D = .ok r ∧ r.2.2 = recs := by
  unfold hydrate at h
  obtain ⟨r, hr, h⟩ := E.bind_ok h
  split at h
  · cases E.pure_ok h; exact ⟨r, hr, rfl⟩
  · cases h

theorem mem_warnings {dev : Bool} {l : List Adopted} {w : Warn} :
    w ∈ warnings S dev l ↔ dev = true ∧ ∃ a ∈ l, w ∈ warn1 S a := by
  unfold warnings; cases dev <;> simp

/-- The String of a client value: empty for undefined and null. -/
def ClientText (S : MCtx V) (v : V) (s : String) : Prop :=
  (S.nullish v = true ∧ s = "") ∨ (S.nullish v = false ∧ S.text v = .ok s)

theorem srcs_iff {name : Str} {vals : List (String × V)} {srcs : List (String × String)}
    (h : mapR (srcOf S) (vals.filter fun p => keepsServerValue name p.1.toList) = .ok srcs) {k s : String} :
    (k, s) ∈ srcs ↔ ∃ v, (k, v) ∈ vals ∧ keepsServerValue name k.toList = true ∧ ClientText S v s := by
  have one : ∀ (p : String × V) (q : String × String), srcOf S p = .ok q → q.1 = p.1 ∧ ClientText S p.2 q.2 := by
    intro p q h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    refine ⟨rfl, ?_⟩
    unfold clientText at hs
    cases hn : S.nullish p.2 with
    | true => rw [hn] at hs; exact .inl ⟨hn, (E.pure_ok hs).symm⟩
    | false => rw [hn] at hs; exact .inr ⟨hn, hs⟩
  constructor
  · intro hm
    obtain ⟨p, hp, hf⟩ := Pkg19CustomElements08.mapR_from h _ hm
    obtain ⟨h1, h2⟩ := one _ _ hf
    obtain ⟨h3, h4⟩ := List.mem_filter.mp hp
    subst h1
    exact ⟨p.2, h3, h4, h2⟩
  · rintro ⟨v, hv, hk, ht⟩
    obtain ⟨q, hq, hf⟩ := Pkg19CustomElements08.mapR_to h (k, v) (List.mem_filter.mpr ⟨hv, hk⟩)
    obtain ⟨h1, h2⟩ := one _ _ hf
    have : q = (k, s) := by
      refine Prod.ext h1 ?_
      rcases ht with ⟨a, rfl⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
      · exact d
      · rw [a] at c; cases c
      · rw [a] at c; cases c
      · rw [b] at d; cases d; rfl
    exact this ▸ hq

/-- **The warning for a kept URL** (attr.runtime.hydration-src-warning, markup.ignore.runtime): a hydration that ends has
    the warning `hydration_attribute_changed` at the position `p` exactly in development mode, for an element of the
    template at `p` that was hydrated over a DOM element in the state `st`, if it has an attribute `src`, `srcset`, or
    `href` on a `link` (`keepsServerValue`) whose client value differs from the server value, and no comment that applies
    to it or to a node around it ignores the code. -/
theorem src_warning {ns : List Nd} {D D' : List DT} {recs : List Adopted} {dev : Bool} {p : Nat}
    (h : hydrate S M runes sc ns D = .ok (D', recs)) :
    ⟨attributeChanged, p⟩ ∈ warnings S dev recs ↔ dev = true ∧
      ∃ cs ens tag items kids i ns' name st ks X vals, Meets S M runes sc [] [] ns D cs (.el p ens tag items kids)
          (.el i ns' name st ks :: X) ∧
        isTag "noscript" ens tag = false ∧ clientVals S ens tag items sc = .ok vals ∧
        (∃ k v s, (k, v) ∈ vals ∧ keepsServerValue (tagName ens tag).toList k.toList = true ∧ ClientText S v s ∧
          Differs S k ((st.attr k).getD "") s) ∧
        ¬ ∃ d ∈ cs, Ignoring runes d attributeChanged := by
  obtain ⟨r, hr, rfl⟩ := hydrate_ok h
  rw [mem_warnings]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨a, ha, hw⟩
    obtain ⟨cs, n, X, h1, h2⟩ := (adopted_iff hr).mp ha
    cases h2 with
    | html _ _ =>
      simp only [warn1] at hw
      split at hw
      · cases hw
      · rw [List.mem_singleton] at hw; exact absurd (congrArg Warn.code hw) codes_ne
    | el hn hv hsr =>
      simp only [warn1] at hw
      split at hw
      · cases hw
      · rename_i hig
        obtain ⟨⟨k, s⟩, hks, hp⟩ := List.mem_map.mp hw
        cases hp
        obtain ⟨hks, hch⟩ := List.mem_filter.mp hks
        obtain ⟨v, hv1, hv2, hv3⟩ := (srcs_iff hsr).mp hks
        refine ⟨cs, _, _, _, _, _, _, _, _, _, _, _, h1, hn, hv, ⟨k, v, s, hv1, hv2, hv3, changed_iff.mp hch⟩, ?_⟩
        rwa [List.contains_iff_mem, codesL_iff attribute_code] at hig
  · rintro ⟨cs, ens, tag, items, kids, i, ns', name, st, ks, X, vals, h1, hn, hv, ⟨k, v, s, hv1, hv2, hv3, hd⟩, hig⟩
    -- the client values of the element were converted, since hydration ended
    have hex : ∀ {out own ms D₀ cs' n Y} {r' : HOut}, Meets S M runes sc out own ms D₀ cs' n Y →
        hydL S M runes (codesL runes out) (codesL runes own) sc ms D₀ = .ok r' →
        ∃ q, hydN S M runes (codesL runes cs') sc n Y = .ok q := by
      intro out own ms D₀ cs' n Y r' hm
      induction hm generalizing r' with
      | comment _ ih =>
        intro h; simp only [hydL] at h
        exact ih (r' := r') (by simpa [codesL] using h)
      | text hs _ ih =>
        intro h; rw [hydL_text, codesL_past] at h
        obtain ⟨s', hs', h⟩ := up_ok h
        rw [hs] at hs'; cases hs'
        obtain ⟨q, hq, _⟩ := E.bind_ok h
        exact ih hq
      | here ht =>
        intro h; rw [hydL_cons ht, ← codesL_append] at h
        obtain ⟨q, hq, _⟩ := E.bind_ok h
        exact ⟨q, hq⟩
      | later ht h0 _ ih =>
        intro h; rw [hydL_cons ht, ← codesL_append] at h
        obtain ⟨r1, h1, h⟩ := E.bind_ok h
        rw [h0] at h1; cases h1
        obtain ⟨q, hq, _⟩ := E.bind_ok h
        exact ih hq
      | @inside _ _ _ _ _ _ _ _ _ m hsub _ ih =>
        intro h
        have ht : m.trivia = false := by cases hsub <;> rfl
        rw [hydL_cons ht, ← codesL_append] at h
        obtain ⟨r0, h0, _⟩ := E.bind_ok h
        cases hsub with
        | el hn hta =>
          obtain ⟨_, _, _, _, _, _, _, _, _, he, _, _, _, _, hk⟩ := hydN_el hn h0
          cases he
          rcases hk with ⟨hk, _⟩ | ⟨_, q, hq, _⟩
          · rw [hta] at hk; cases hk
          · exact ih hq
        | yes hv htr =>
          simp only [hydN] at h0
          obtain ⟨v', hv', h0⟩ := up_ok h0
          rw [hv] at hv'; cases hv'
          simp only [htr, ↓reduceIte] at h0
          split at h0
          · obtain ⟨q, hq, _⟩ := E.bind_ok h0; exact ih hq
          · cases h0
        | no hv htr =>
          simp only [hydN] at h0
          obtain ⟨v', hv', h0⟩ := up_ok h0
          rw [hv] at hv'; cases hv'
          simp only [htr, Bool.false_eq_true, ↓reduceIte] at h0
          split at h0
          · obtain ⟨q, hq, _⟩ := E.bind_ok h0; exact ih hq
          · cases h0
    obtain ⟨q, hq⟩ := hex h1 hr
    obtain ⟨_, _, _, _, vals', srcs, _, _, _, he, hv', hsr, _, _, _⟩ := hydN_el hn hq
    cases he
    rw [hv] at hv'; cases hv'
    refine ⟨_, (adopted_iff hr).mpr ⟨cs, _, _, h1, .el hn hv hsr⟩, ?_⟩
    simp only [warn1]
    rw [← codesL_iff attribute_code, ← List.contains_iff_mem] at hig
    rw [ite_eq_right hig, List.mem_map]
    exact ⟨(k, s), List.mem_filter.mpr ⟨(srcs_iff hsr).mpr ⟨v, hv1, hv2, hv3⟩, changed_iff.mpr hd⟩, rfl⟩

/-- **One warning for each kept URL that differs** (attr.runtime.hydration-src-warning): when an element is hydrated, its
    record `a` gives, for the attributes whose server value is kept (`keepsServerValue`), in order, one warning for each
    one whose client value differs and none for the others; and none at all if one of the codes ignored for it, those of
    `codesL runes cs`, is this one. -/
theorem src_warning_each {cs : List String} {pos : Nat} {ns : Ns} {tag : String} {items : List It} {kids : List Nd}
    {i : Nat} {ns' : Ns} {name : Str} {st : Form} {ks D : List DT} {r : HOut} (hn : isTag "noscript" ns tag = false)
    (h : hydN S M runes (codesL runes cs) sc (.el pos ns tag items kids) (.el i ns' name st ks :: D) = .ok r) :
    ∃ vals a recs wss, clientVals S ns tag items sc = .ok vals ∧ r.2.2 = a :: recs ∧
      Pairs (fun (p : String × V) (ws : List Warn) => ∃ s, ClientText S p.2 s ∧
          ((Differs S p.1 ((st.attr p.1).getD "") s ∧ ws = [⟨attributeChanged, pos⟩]) ∨
            (¬ Differs S p.1 ((st.attr p.1).getD "") s ∧ ws = [])))
        (vals.filter fun p => keepsServerValue (tagName ns tag).toList p.1.toList) wss ∧
      ((¬ ∃ d ∈ cs, Ignoring runes d attributeChanged) → warn1 S a = wss.flatten) ∧
      ((∃ d ∈ cs, Ignoring runes d attributeChanged) → warn1 S a = []) := by
  obtain ⟨i', st0, ks0, D', vals, srcs, st', ks', recs, he, hv, hsr, _, rfl, _⟩ := hydN_el hn h
  cases he
  have key : ∀ {l : List (String × V)} {srcs : List (String × String)}, mapR (srcOf S) l = .ok srcs →
      ∃ wss, Pairs (fun (p : String × V) (ws : List Warn) => ∃ s, ClientText S p.2 s ∧
          ((Differs S p.1 ((st.attr p.1).getD "") s ∧ ws = [⟨attributeChanged, pos⟩]) ∨
            (¬ Differs S p.1 ((st.attr p.1).getD "") s ∧ ws = []))) l wss ∧
        (srcs.filter fun p => changed S p.1 ((st.attr p.1).getD "") p.2).map (fun _ => (⟨attributeChanged, pos⟩ : Warn)) =
          wss.flatten := by
    intro l
    induction l with
    | nil => intro srcs h; cases E.pure_ok h; exact ⟨[], .nil, rfl⟩
    | cons p l ih =>
      intro srcs h
      obtain ⟨⟨k, s⟩, hq, h⟩ := E.bind_ok h
      obtain ⟨qs, hqs, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨wss, h1, h2⟩ := ih hqs
      obtain ⟨s', hs, hq⟩ := E.bind_ok hq
      cases E.pure_ok hq
      have ht : ClientText S p.2 s := by
        unfold clientText at hs
        cases hn : S.nullish p.2 with
        | true => rw [hn] at hs; exact .inl ⟨hn, (E.pure_ok hs).symm⟩
        | false => rw [hn] at hs; exact .inr ⟨hn, hs⟩
      by_cases hd : Differs S p.1 ((st.attr p.1).getD "") s
      · refine ⟨[⟨attributeChanged, pos⟩] :: wss, .cons ⟨s, ht, .inl ⟨hd, rfl⟩⟩ h1, ?_⟩
        rw [List.filter_cons]; dsimp only; rw [ite_eq_left (changed_iff.mpr hd), List.map_cons, h2]; rfl
      · refine ⟨[] :: wss, .cons ⟨s, ht, .inr ⟨hd, rfl⟩⟩ h1, ?_⟩
        rw [List.filter_cons]; dsimp only; rw [ite_eq_right (fun e => hd (changed_iff.mp e)), h2]; rfl
  obtain ⟨wss, h1, h2⟩ := key hsr
  refine ⟨vals, _, recs, wss, hv, rfl, h1, fun hig => ?_, fun hig => ?_⟩
  · simp only [warn1]
    rw [← codesL_iff attribute_code, ← List.contains_iff_mem] at hig
    rw [ite_eq_right hig]; exact h2
  · simp only [warn1]
    rw [← codesL_iff attribute_code, ← List.contains_iff_mem] at hig
    rw [ite_eq_left hig]

/-- **The warning for a changed HTML tag** (markup.ignore.runtime, hydrate.html): `hydration_html_changed` at `p` exactly in
    development mode, for an HTML tag at `p` whose String differs from the server content, if no comment that applies to
    it or to a node around it ignores the code. -/
theorem html_warning {ns : List Nd} {D D' : List DT} {recs : List Adopted} {dev : Bool} {p : Nat}
    (h : hydrate S M runes sc ns D = .ok (D', recs)) :
    ⟨htmlChanged, p⟩ ∈ warnings S dev recs ↔ dev = true ∧
      ∃ cs e c X v s, Meets S M runes sc [] [] ns D cs (.html p e) (.comment c :: X) ∧
        S.srv.eval sc e = .ok v ∧ S.srv.text v = .ok s ∧ (rawOf X).1 ≠ s ∧
        ¬ ∃ d ∈ cs, Ignoring runes d htmlChanged := by
  obtain ⟨r, hr, rfl⟩ := hydrate_ok h
  rw [mem_warnings]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨a, ha, hw⟩
    obtain ⟨cs, n, X, h1, h2⟩ := (adopted_iff hr).mp ha
    cases h2 with
    | el _ _ _ =>
      simp only [warn1] at hw
      split at hw
      · cases hw
      · obtain ⟨_, _, hp⟩ := List.mem_map.mp hw; exact absurd (congrArg Warn.code hp) codes_ne
    | html hv hs =>
      simp only [warn1] at hw
      split at hw
      · cases hw
      · rename_i hig
        rw [List.mem_singleton] at hw; cases hw
        rw [Bool.or_eq_true, not_or, List.contains_iff_mem, codesL_iff html_code, beq_iff_eq] at hig
        exact ⟨cs, _, _, _, _, _, h1, hv, hs, hig.2, hig.1⟩
  · rintro ⟨cs, e, c, X, v, s, h1, hv, hs, hne, hig⟩
    refine ⟨_, (adopted_iff hr).mpr ⟨cs, _, _, h1, .html hv hs⟩, ?_⟩
    simp only [warn1]
    rw [← codesL_iff html_code, ← List.contains_iff_mem] at hig
    rw [ite_eq_right (by rw [Bool.or_eq_true, not_or, beq_iff_eq]; exact ⟨hig, hne⟩)]
    exact List.mem_singleton.mpr rfl

end warnings

end SvelteSSR.Pkg02Markup15
