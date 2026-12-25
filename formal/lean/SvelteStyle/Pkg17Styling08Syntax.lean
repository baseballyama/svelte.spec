/-
  Annex D.8 (SvelteStyle), work package 17-styling-08: the hypotheses `wfCx` and `headOk` of the
  theorems on specificity hold for every style sheet that the syntax and the early errors accept
  (sec-style-sheet-abstract-syntax, sec-style-early-errors-list).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling08Sheet
import SvelteStyle.FullErrors

namespace SvelteStyle.Pkg17Styling08

open SvelteStyle

/-! ## What the syntax guarantees -/

/-- The combinators of a complex selector as the syntax gives them: the first relative selector does
    not have the descendant combinator (white space before it is not one), and every other one has a
    combinator (sec-style-sheet-abstract-syntax). -/
def synCombs : List Rel → Bool
  | [] => false
  | r :: rs => r.comb != some .desc && rs.all (fun r => r.comb.isSome)

mutual

/-- A simple selector of the abstract syntax: `.S` is no source text, and complex selectors in
    arguments are not empty and have the combinators of `synCombs`
    (sec-style-sheet-abstract-syntax). -/
def synS : Simple → Bool
  | .scope => false
  | .pc _ (some a) => synList a
  | .pe _ (some a) => synList a
  | _ => true

/-- `synS` for a list of complex selectors (sec-style-sheet-abstract-syntax). -/
def synList : List Cx → Bool
  | [] => true
  | ⟨_, rels⟩ :: cs => synCombs rels && synRels rels && synList cs

/-- `synS` for relative selectors (sec-style-sheet-abstract-syntax). -/
def synRels : List Rel → Bool
  | [] => true
  | ⟨_, _, sels⟩ :: rs => synSels sels && synRels rs

/-- `synS` for a compound selector (sec-style-sheet-abstract-syntax). -/
def synSels : List Simple → Bool
  | [] => true
  | s :: ss => synS s && synSels ss

end

mutual

/-- The ids of the complex selectors that are arguments of a `:global(...)`, itself outside of
    pseudo-classes or in the arguments of `:is`, `:where`, `:has` or `:not` (css.global.fn). -/
def globIdsS : Simple → List Nat
  | .pc n (some a) =>
    if n == "is" || n == "where" || n == "has" || n == "not" then globIds a
    else if n == "global" then a.map (·.id) else []
  | _ => []

/-- `globIdsS` for a list of complex selectors (css.global.fn). -/
def globIds : List Cx → List Nat
  | [] => []
  | ⟨_, rels⟩ :: cs => globIdsRels rels ++ globIds cs

/-- `globIdsS` for relative selectors (css.global.fn). -/
def globIdsRels : List Rel → List Nat
  | [] => []
  | ⟨_, _, sels⟩ :: rs => globIdsSels sels ++ globIdsRels rs

/-- `globIdsS` for a compound selector (css.global.fn). -/
def globIdsSels : List Simple → List Nat
  | [] => []
  | s :: ss => globIdsS s ++ globIdsSels ss

end

/-- No complex selector that is an argument of `:global(...)` has the id of one in the arguments of
    `:is`, `:where`, `:has` or `:not`: a consequence of ids being unique in the style sheet
    (sec-style-sheet-abstract-syntax). -/
def idsApart (sel : List Cx) : Bool := (globIds sel).all fun i => !(argIds sel).contains i

mutual

/-- The style sheet is one that the syntax gives, with unique ids
    (sec-style-sheet-abstract-syntax). No early error is part of this definition. -/
def synItems : List Item → Bool
  | [] => true
  | .rule sel block :: is => synList sel && idsApart sel && synItems block && synItems is
  | .at _ _ (some b) :: is => synItems b && synItems is
  | _ :: is => synItems is

end

/-! ## The hypotheses of the theorems -/

mutual

theorem syn_bS (D : List Nat) (s : Simple) (h : synS s = true) : bS D s = 0 := by
  match s with
  | .scope => simp [synS] at h
  | .pc n (some a) =>
    rw [synS] at h
    rw [bS, syn_bList D a h]; simp
  | .pe n (some a) =>
    rw [synS] at h
    rw [bS, syn_bList D a h]; simp
  | .pc n none => rw [bS] <;> simp
  | .pe n none => rw [bS] <;> simp
  | .nest => rw [bS] <;> simp
  | .type _ _ => rw [bS] <;> simp
  | .id _ => rw [bS] <;> simp
  | .cls _ => rw [bS] <;> simp
  | .attr _ _ _ _ => rw [bS] <;> simp
  | .nth _ => rw [bS] <;> simp
  | .pct _ => rw [bS] <;> simp

theorem syn_bList (D : List Nat) (l : List Cx) (h : synList l = true) : bList D l = 0 := by
  match l with
  | [] => rw [bList]
  | ⟨i, rels⟩ :: cs =>
    rw [synList, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [bList, syn_bRels D rels h.1.2, syn_bList D cs h.2]
    split <;> rfl

theorem syn_bRels (D : List Nat) (l : List Rel) (h : synRels l = true) : bRels D l = 0 := by
  match l with
  | [] => rw [bRels]
  | ⟨_, _, sels⟩ :: rs =>
    rw [synRels, Bool.and_eq_true] at h
    rw [bRels, syn_bSels D sels h.1, syn_bRels D rs h.2]

theorem syn_bSels (D : List Nat) (l : List Simple) (h : synSels l = true) : bSels D l = 0 := by
  match l with
  | [] => rw [bSels]
  | s :: ss =>
    rw [synSels, Bool.and_eq_true] at h
    rw [bSels, syn_bS D s h.1, syn_bSels D ss h.2]

end

theorem startsBlock_global {r : Rel} (h : r.startsBlock = true) : r.isGlobal = true := by
  obtain ⟨i, c, sels⟩ := r
  unfold Rel.startsBlock at h
  unfold Rel.isGlobal
  split at h
  · rename_i s ss heq
    simp only at heq
    subst heq
    unfold Simple.isBareGlobal at h
    split at h
    · simp [selsGlobal]
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A complex selector in pseudo-class arguments without early errors does not begin with a bare
    `:global` (css.global-block.placement). -/
theorem args_start (hp : Bool) (i : Nat) (rels : List Rel) (hs : synCombs rels = true)
    (h : cxOwnErrs hp true ⟨i, rels⟩ = []) : rels.all (fun r => !startsNest true r) = true := by
  match rels with
  | [] => rfl
  | r :: rs =>
    rw [synCombs, Bool.and_eq_true] at hs
    rw [List.all_cons, Bool.and_eq_true]
    constructor
    · cases hb : r.startsBlock with
      | false => simp [startsNest, hb]
      | true =>
        exfalso
        unfold cxOwnErrs at h
        simp only [List.findIdx?_cons, startsBlock_global hb, ↓reduceIte] at h
        simp [hb] at h
    · rw [List.all_eq_true]
      intro x hx
      have := List.all_eq_true.mp hs.2 x hx
      simp only [startsNest, Bool.true_and]
      cases hc : x.comb with
      | none => rw [hc] at this; simp at this
      | some c => simp

mutual

theorem syn_wfS (hp : Bool) (D : List Nat) (s : Simple) (h : synS s = true)
    (he : selsArgErrs hp [s] = []) (hD : ∀ i ∈ globIdsS s, D.contains i = false) :
    wfS D s = true := by
  match s with
  | .pc n (some a) =>
    rw [synS] at h
    rw [selsArgErrs, List.append_eq_nil_iff] at he
    rw [wfS]
    rw [globIdsS] at hD
    split
    · rename_i hl
      rw [ite_eq_left hl] at hD
      exact syn_wfList hp D a h he.1 hD
    · rename_i hl
      rw [ite_eq_right hl] at hD
      by_cases hn : (n == "global") = true
      · rw [ite_eq_left hn] at hD
        rw [Bool.or_eq_true]; right
        rw [List.all_eq_true]
        intro c hc
        have hne : c.rels.isEmpty = false := by
          clear hD he
          induction a with
          | nil => simp at hc
          | cons x xs ih =>
            obtain ⟨i, rels⟩ := x
            rw [synList, Bool.and_eq_true, Bool.and_eq_true] at h
            rcases List.mem_cons.mp hc with rfl | hc
            · cases rels with
              | nil => simp [synCombs] at h
              | cons => rfl
            · exact ih h.2 hc
        rw [hne, hD c.id (List.mem_map_of_mem hc)]; rfl
      · rw [Bool.or_eq_true]; left; simpa using hn
  | .pc n none => rw [wfS]; simp
  | .pe n none => rw [wfS]; simp
  | .pe n (some a) => rw [wfS]; simp
  | .scope => rw [wfS]; simp
  | .nest => rw [wfS]; simp
  | .type _ _ => rw [wfS]; simp
  | .id _ => rw [wfS]; simp
  | .cls _ => rw [wfS]; simp
  | .attr _ _ _ _ => rw [wfS]; simp
  | .nth _ => rw [wfS]; simp
  | .pct _ => rw [wfS]; simp

theorem syn_wfList (hp : Bool) (D : List Nat) (l : List Cx) (h : synList l = true)
    (he : cxsErrs hp true l = []) (hD : ∀ i ∈ globIds l, D.contains i = false) :
    wfList D l = true := by
  match l with
  | [] => rw [wfList]
  | ⟨i, rels⟩ :: cs =>
    rw [synList, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [cxsErrs, List.append_eq_nil_iff, List.append_eq_nil_iff] at he
    rw [globIds] at hD
    rw [wfList, syn_bRels D rels h.1.2, args_start hp i rels h.1.1 he.1.1,
      syn_wfRels hp D rels h.1.2 he.1.2 (fun i hi => hD i (List.mem_append_left _ hi)),
      syn_wfList hp D cs h.2 he.2 (fun i hi => hD i (List.mem_append_right _ hi))]
    rfl

theorem syn_wfRels (hp : Bool) (D : List Nat) (l : List Rel) (h : synRels l = true)
    (he : relsArgErrs hp l = []) (hD : ∀ i ∈ globIdsRels l, D.contains i = false) :
    wfRels D l = true := by
  match l with
  | [] => rw [wfRels]
  | ⟨_, _, sels⟩ :: rs =>
    rw [synRels, Bool.and_eq_true] at h
    rw [relsArgErrs, List.append_eq_nil_iff] at he
    rw [globIdsRels] at hD
    rw [wfRels, syn_wfSels hp D sels h.1 he.1 (fun i hi => hD i (List.mem_append_left _ hi)),
      syn_wfRels hp D rs h.2 he.2 (fun i hi => hD i (List.mem_append_right _ hi))]
    rfl

theorem syn_wfSels (hp : Bool) (D : List Nat) (l : List Simple) (h : synSels l = true)
    (he : selsArgErrs hp l = []) (hD : ∀ i ∈ globIdsSels l, D.contains i = false) :
    wfSels D l = true := by
  match l with
  | [] => rw [wfSels]
  | s :: ss =>
    rw [synSels, Bool.and_eq_true] at h
    rw [globIdsSels] at hD
    have he' : selsArgErrs hp [s] = [] ∧ selsArgErrs hp ss = [] := by
      match s with
      | .pc n (some a) =>
        rw [selsArgErrs, List.append_eq_nil_iff] at he
        rw [selsArgErrs, he.1, selsArgErrs]; exact ⟨rfl, he.2⟩
      | .pc n none => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .pe n none => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .pe n (some a) => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .scope => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .nest => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .type _ _ => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .id _ => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .cls _ => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .attr _ _ _ _ => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .nth _ => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
      | .pct _ => rw [selsArgErrs] at he <;> simp_all [selsArgErrs]
    rw [wfSels, syn_wfS hp D s h.1 he'.1 (fun i hi => hD i (List.mem_append_left _ hi)),
      syn_wfSels hp D ss h.2 he'.2 (fun i hi => hD i (List.mem_append_right _ hi))]
    rfl

end

theorem synList_mem {l : List Cx} (h : synList l = true) {c : Cx} (hc : c ∈ l) :
    synCombs c.rels = true ∧ synRels c.rels = true := by
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨i, rels⟩ := x
    rw [synList, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih h.2 hc

theorem cxsErrs_mem {hp ia : Bool} {l : List Cx} (h : cxsErrs hp ia l = []) {c : Cx} (hc : c ∈ l) :
    relsArgErrs hp c.rels = [] := by
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨i, rels⟩ := x
    rw [cxsErrs, List.append_eq_nil_iff, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1.2
    · exact ih h.2 hc

theorem globIds_mem {l : List Cx} {c : Cx} (hc : c ∈ l) {i : Nat} (hi : i ∈ globIdsRels c.rels) :
    i ∈ globIds l := by
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨j, rels⟩ := x
    rw [globIds, List.mem_append]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Or.inl hi
    · exact Or.inr (ih hc)

theorem argIds_mem {l : List Cx} {c : Cx} (hc : c ∈ l) {i : Nat} (hi : i ∈ argIdsRels c.rels) :
    i ∈ argIds l := by
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨j, rels⟩ := x
    rw [argIds, List.mem_append, List.mem_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (ih hc)

/-- A rule without early errors has no complex selector that begins with `> :global` and has
    nothing else in that relative selector (css.global-block.combinator). -/
theorem head_of_errs (hp : Bool) (sel : List Cx) (block : List Item) (c : Cx)
    (hs : synCombs c.rels = true)
    (h : c.rels.zipIdx.flatMap (fun (r, idx) => bareGlobalErrs hp sel block c idx r) = []) :
    headOk c = true := by
  obtain ⟨i, rels⟩ := c
  match rels with
  | [] => simp [synCombs] at hs
  | r :: rs =>
    simp only [headOk]
    cases hb : r.startsBlock with
    | false => rfl
    | true =>
      simp only [synCombs, Bool.and_eq_true] at hs
      simp only [List.zipIdx_cons, List.flatMap_cons, List.append_eq_nil_iff] at h
      have h1 := h.1
      have hf : firstBareGlobal r.sels = some 0 := by
        unfold Rel.startsBlock at hb
        split at hb
        · rename_i s ss heq
          simp [firstBareGlobal, heq, List.findIdx?_cons, hb]
        · exact absurd hb (by simp)
      unfold bareGlobalErrs at h1
      rw [hf] at h1
      simp only [List.append_eq_nil_iff] at h1
      have h2 := h1.1.1.2
      cases hc : r.comb with
      | none => simp
      | some k =>
        exfalso
        cases k <;> simp_all
        · exact absurd hs.1 (by decide)
        · exact absurd h1.1.1.2.1.1.1 (by decide)
        · exact absurd h1.1.1.2.1.1.2 (by decide)
        · exact absurd h1.1.1.2.1.2 (by decide)
        · exact absurd h1.1.1.2.2 (by decide)

/-- **Theorem (sec-style-early-errors-list, css.global-block.placement,
    css.global-block.combinator).** The hypotheses `wfCx` and `headOk` of the theorems on
    specificity hold for every rule, at any depth, of every style sheet that the syntax gives
    (`synItems`) and that has no early error, whatever the analysis marks as used. -/
theorem wfItems_of_errors (used : List Nat) (parent : Option ParentInfo) (items : List Item)
    (hs : synItems items = true) (he : itemsErrs parent items = []) : wfItems used items = true := by
  match items with
  | [] => rw [wfItems]
  | .rule sel block :: is =>
    rw [synItems, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [itemsErrs, List.append_eq_nil_iff, List.append_eq_nil_iff] at he
    obtain ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ := hs
    rw [wfItems, wfItems_of_errors used _ block hs3 he.1.2, wfItems_of_errors used _ is hs4 he.2]
    simp only [Bool.and_true]
    have hr := he.1.1
    unfold ruleErrs at hr
    simp only [List.append_eq_nil_iff] at hr
    rw [List.all_eq_true]
    intro c hc
    have hsc := synList_mem hs1 hc
    have hec := cxsErrs_mem hr.1.1.1.1 hc
    have hh := head_of_errs _ sel block c hsc.1 (List.flatMap_eq_nil_iff.mp hr.1.1.1.2 c hc)
    have h1 := syn_wfRels _ [] c.rels hsc.2 hec (by simp)
    have h2 := syn_wfRels _ (unusedArgs used sel) c.rels hsc.2 hec (by
      intro i hi
      have hg := List.all_eq_true.mp hs2 i (globIds_mem hc hi)
      rw [Bool.eq_false_iff]
      intro hu
      simp only [unusedArgs, List.contains_iff_mem, List.mem_filter, List.mem_flatMap] at hu
      obtain ⟨⟨c', hc', hi'⟩, _⟩ := hu
      have := argIds_mem hc' hi'
      simp [this] at hg)
    simp only [wfCx, syn_bRels _ _ hsc.2, h1, h2, hh]
    rfl
  | .at n p (some b) :: is =>
    rw [synItems, Bool.and_eq_true] at hs
    rw [itemsErrs, List.append_eq_nil_iff] at he
    rw [wfItems, wfItems_of_errors used _ b hs.1 he.1, wfItems_of_errors used _ is hs.2 he.2]
    rfl
  | .at n p none :: is =>
    rw [synItems] at hs
    · rw [itemsErrs] at he
      · rw [wfItems]
        · exact wfItems_of_errors used _ is hs he
        all_goals simp
      all_goals simp
    all_goals simp
  | .decl p v :: is =>
    rw [synItems] at hs
    · rw [itemsErrs] at he
      · rw [wfItems]
        · exact wfItems_of_errors used _ is hs he
        all_goals simp
      all_goals simp
    all_goals simp

/-- `wfItems_of_errors` for a style sheet (sec-style-early-errors-list). -/
theorem wf_of_sheetErrors (used : List Nat) (sheet : List Item) (hs : synItems sheet = true)
    (he : sheetErrors sheet = []) : wfItems used sheet = true :=
  wfItems_of_errors used none sheet hs he

end SvelteStyle.Pkg17Styling08
