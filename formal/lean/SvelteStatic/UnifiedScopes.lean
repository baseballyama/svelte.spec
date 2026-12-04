/-
  Annex D.5 (SvelteStatic), row 03: the scope numbers of the oracle derived from the scope
  analysis identify scopes across groups (scope.duplicate, sec-scope-tree item 4;
  sec-annex-d-static-unified).

  `deriveStatic` (SvelteStatic/EsCommand.lean) numbers the scopes of group `k` with
  `offsets[k] + scopeNumber A d.scope`, where `offsets` are the prefix sums of the numbers of
  scopes of the groups, and answers `JsStatic.declScope sp` by looking the span `sp` up in that
  table. `derivedNumber_eq_iff` proves that two numbers are equal exactly when the declarations are
  in the same group and the analysis puts them in the same scope; `derived_declScope_iff` carries it
  to `declScope`, under the hypothesis that the spans of declarations name one scope; and
  `checkUnified_duplicate` instantiates `check_function_duplicate` for the unified check.
-/
import SvelteStatic.UnifiedFull
import SvelteStatic.RuleTheorems

namespace SvelteStatic.Unified

open SvelteCore SvelteStatic.Es SvelteStatic.Rows

/-! ## The offsets -/

/-- The offsets of the groups (as `deriveStatic` computes them, sec-annex-d-static-es): the prefix
    sums of `ls`. -/
def offsetsOf (ls : List Nat) : List Nat :=
  ls.foldl (fun (acc : List Nat) n => acc ++ [acc.getLastD 0 + n]) [0]

theorem foldl_offsets (ls : List Nat) :
    ∀ acc : List Nat, acc ≠ [] →
      ls.foldl (fun (acc : List Nat) n => acc ++ [acc.getLastD 0 + n]) acc =
        acc ++ (List.range ls.length).map (fun i => acc.getLastD 0 + (ls.take (i + 1)).sum) := by
  induction ls with
  | nil => intro acc _; simp
  | cons n ns ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    rw [ih (acc ++ [acc.getLastD 0 + n]) (by simp)]
    have hl : (acc ++ [acc.getLastD 0 + n]).getLastD 0 = acc.getLastD 0 + n := by
      simp [List.getLastD_eq_getLast?]
    rw [hl, List.length_cons, List.range_succ_eq_map, List.map_cons, List.append_assoc]
    congr 1
    simp only [List.take_succ_cons, List.sum_cons, List.take_zero, List.sum_nil, Nat.add_zero,
      List.map_map, List.singleton_append, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.succ_eq_add_one]
    omega

/-- The offset of group `k` is the number of scopes of the groups before it. -/
theorem offsetsOf_getD (ls : List Nat) (k : Nat) (hk : k ≤ ls.length) :
    (offsetsOf ls).getD k 0 = (ls.take k).sum := by
  unfold offsetsOf
  rw [foldl_offsets ls [0] (by simp)]
  cases k with
  | zero => simp
  | succ k =>
    have hk' : k < ls.length := by omega
    rw [List.getD_eq_getElem?_getD, List.singleton_append, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_range hk']
    simp

theorem take_sum_le (ls : List Nat) {i j : Nat} (h : i ≤ j) : (ls.take i).sum ≤ (ls.take j).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.sum_append]
  omega

theorem take_succ_sum (ls : List Nat) (i : Nat) (hi : i < ls.length) :
    (ls.take (i + 1)).sum = (ls.take i).sum + ls[i] := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hi]
  simp

/-! ## The numbers of scopes -/

theorem scopeNumber_pos (A : List Item) (s : ScopeId) : 1 ≤ scopeNumber A s := by
  unfold scopeNumber; omega

theorem scopeNumber_le (A : List Item) (d : Decl) (h : d ∈ decls A) :
    scopeNumber A d.scope ≤ (scopeList A).length := by
  unfold scopeNumber
  have hm : d.scope ∈ scopeList A := (mem_scopeList A _).mpr ⟨d, h, rfl⟩
  have := List.idxOf_lt_length_of_mem hm
  omega

/-- The number that `deriveStatic` gives the scope of a declaration of group `k` (scope.duplicate,
    sec-annex-d-static-es). -/
def derivedNumber (gs : List (Group × List Item)) (k : Nat) (A : List Item) (d : Decl) : Nat :=
  (offsetsOf (gs.map (fun (_, A) => (scopeList A).length))).getD k 0 + scopeNumber A d.scope

theorem derivedNumber_bounds (gs : List (Group × List Item)) (k : Nat) (hk : k < gs.length)
    (d : Decl) (h : d ∈ decls gs[k].2) :
    ((gs.map (fun (_, A) => (scopeList A).length)).take k).sum < derivedNumber gs k gs[k].2 d ∧
      derivedNumber gs k gs[k].2 d ≤ ((gs.map (fun (_, A) => (scopeList A).length)).take (k + 1)).sum := by
  have hlen : k < (gs.map (fun (_, A) => (scopeList A).length)).length := by simpa using hk
  unfold derivedNumber
  rw [offsetsOf_getD _ k (by omega), take_succ_sum _ k hlen]
  have h1 := scopeNumber_pos gs[k].2 d.scope
  have h2 := scopeNumber_le gs[k].2 d h
  simp only [List.getElem_map]
  omega

/-- **The derived scope numbers identify scopes across groups** (scope.duplicate,
    sec-scope-tree item 4): for declarations of the analyses of groups `i` and `j`, the numbers that
    `deriveStatic` gives their scopes are equal exactly when the groups are the same and the
    analysis puts the declarations in the same scope. -/
theorem derivedNumber_eq_iff (gs : List (Group × List Item)) {i j : Nat} (hi : i < gs.length)
    (hj : j < gs.length) {d₁ d₂ : Decl} (h₁ : d₁ ∈ decls gs[i].2) (h₂ : d₂ ∈ decls gs[j].2) :
    derivedNumber gs i gs[i].2 d₁ = derivedNumber gs j gs[j].2 d₂ ↔ i = j ∧ d₁.scope = d₂.scope := by
  have b₁ := derivedNumber_bounds gs i hi d₁ h₁
  have b₂ := derivedNumber_bounds gs j hj d₂ h₂
  constructor
  · intro h
    have hij : i = j := by
      rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · have := take_sum_le (gs.map (fun (_, A) => (scopeList A).length)) (show i + 1 ≤ j by omega)
        omega
      · exact heq
      · have := take_sum_le (gs.map (fun (_, A) => (scopeList A).length)) (show j + 1 ≤ i by omega)
        omega
    subst hij
    refine ⟨rfl, ?_⟩
    unfold derivedNumber at h
    have hs : scopeNumber gs[i].2 d₁.scope = scopeNumber gs[i].2 d₂.scope := by
      omega
    exact (scopeNumber_inj gs[i].2 d₁ d₂ h₁ h₂).mp hs
  · rintro ⟨rfl, hs⟩
    unfold derivedNumber
    rw [hs]

/-! ## `declScope` of the derived oracle -/

/-- The entries of `deriveStatic` for the declarations of the groups (sec-annex-d-static-es). -/
def derivedEntries (gs : List (Group × List Item)) : List ScopeEntry :=
  gs.zipIdx.flatMap fun ((_, A), k) =>
    (decls A).map (fun d => ScopeEntry.mk d.sp
      ((offsetsOf (gs.map (fun (_, A) => (scopeList A).length))).getD k 0 + scopeNumber A d.scope))

theorem deriveStatic_scopes (gs : List (Group × List Item)) (t : SyntaxTable) (s : StaticTable) :
    (deriveStatic gs t s).scopes =
      s.scopes.filter (fun e => !(groupFor gs e.span).isSome) ++ derivedEntries gs := rfl

theorem mem_derivedEntries (gs : List (Group × List Item)) (e : ScopeEntry) :
    e ∈ derivedEntries gs ↔ ∃ k, ∃ hk : k < gs.length, ∃ d ∈ decls gs[k].2,
      e = ⟨d.sp, derivedNumber gs k gs[k].2 d⟩ := by
  unfold derivedEntries derivedNumber
  simp only [List.mem_flatMap, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨g, A, k, hm, d, hd, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    have hk : k < gs.length := by
      rcases h : gs[k]? with _ | x
      · rw [h] at hm; cases hm
      · exact (List.getElem?_eq_some_iff.mp h).1
    have hgk : gs[k] = (g, A) := by
      rw [List.getElem?_eq_getElem hk] at hm; exact Option.some.inj hm
    refine ⟨k, hk, d, by rw [hgk]; exact hd, ?_⟩
    rw [hgk]
  · rintro ⟨k, hk, d, hd, rfl⟩
    refine ⟨gs[k].1, gs[k].2, k, ?_, d, hd, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_eq_getElem hk]
    · rfl

theorem find_entry {l : List ScopeEntry} {sp : Span} {v : Nat} (hm : ⟨sp, v⟩ ∈ l)
    (hu : ∀ e ∈ l, e.span = sp → e.scope = v) :
    (l.find? (·.span == sp)).elim 0 (·.scope) = v := by
  cases hf : l.find? (·.span == sp) with
  | none =>
    have := List.find?_eq_none.mp hf _ hm
    simp at this
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hs := List.find?_some hf
    simp only [beq_iff_eq] at hs
    exact hu e he hs

/-- The hypothesis on the spans of the declarations (sec-annex-d-static-es): two declarations of
    the groups with the same span are in the same group and the same scope, and no entry of the
    table outside the groups has the span of a declaration of a group. -/
def SpansNameScopes (gs : List (Group × List Item)) (s : StaticTable) : Prop :=
  (∀ k k' (hk : k < gs.length) (hk' : k' < gs.length) (d d' : Decl), d ∈ decls gs[k].2 →
    d' ∈ decls gs[k'].2 → d.sp = d'.sp → k = k' ∧ d.scope = d'.scope) ∧
  (∀ e ∈ s.scopes, (groupFor gs e.span).isSome = false →
    ∀ k (hk : k < gs.length) (d : Decl), d ∈ decls gs[k].2 → e.span ≠ d.sp)

theorem derived_declScope (gs : List (Group × List Item)) (t : SyntaxTable) (s : StaticTable)
    (hsp : SpansNameScopes gs s) {k : Nat} (hk : k < gs.length) {d : Decl} (hd : d ∈ decls gs[k].2) :
    (deriveStatic gs t s).toJsStatic.declScope d.sp = derivedNumber gs k gs[k].2 d := by
  show ((deriveStatic gs t s).scopes.find? (·.span == d.sp)).elim 0 (·.scope) = _
  apply find_entry
  · rw [deriveStatic_scopes]
    exact List.mem_append_right _ ((mem_derivedEntries gs _).mpr ⟨k, hk, d, hd, rfl⟩)
  · intro e he hs
    rw [deriveStatic_scopes, List.mem_append] at he
    rcases he with he | he
    · rw [List.mem_filter] at he
      have hno : (groupFor gs e.span).isSome = false := by simpa using he.2
      exact absurd hs (hsp.2 e he.1 hno k hk d hd)
    · obtain ⟨k', hk', d', hd', rfl⟩ := (mem_derivedEntries gs e).mp he
      obtain ⟨hkk, hsc⟩ := hsp.1 k' k hk' hk d' d hd' hd hs
      subst hkk
      exact (derivedNumber_eq_iff gs hk' hk hd' hd).mpr ⟨rfl, hsc⟩

/-- **`JsStatic.declScope` of the derived oracle identifies scopes** (scope.duplicate,
    sec-scope-tree item 4): under `SpansNameScopes`, the answers of `declScope` for the spans of
    two declarations of the groups are equal exactly when the declarations are in the same group
    and the analysis puts them in the same scope. -/
theorem derived_declScope_iff (gs : List (Group × List Item)) (t : SyntaxTable) (s : StaticTable)
    (hsp : SpansNameScopes gs s) {i j : Nat} (hi : i < gs.length) (hj : j < gs.length)
    {d₁ d₂ : Decl} (h₁ : d₁ ∈ decls gs[i].2) (h₂ : d₂ ∈ decls gs[j].2) :
    (deriveStatic gs t s).toJsStatic.declScope d₁.sp =
        (deriveStatic gs t s).toJsStatic.declScope d₂.sp ↔ i = j ∧ d₁.scope = d₂.scope := by
  rw [derived_declScope gs t s hsp hi h₁, derived_declScope gs t s hsp hj h₂]
  exact derivedNumber_eq_iff gs hi hj h₁ h₂

/-- **`declaration_duplicate` in the unified check from the scope analysis** (scope.duplicate):
    two lexical declarations of one name in one fragment, whose spans are those of declarations
    that the analysis of one group puts in the same scope, give `declaration_duplicate` at the
    later one; this is `check_function_duplicate` with its hypothesis on `declScope` discharged by
    `derived_declScope_iff`. -/
theorem checkUnified_duplicate (u : UInput) (c : Component)
    (hcr : (XCtx.mk (u.ctx c) u.codes u.compileOptions).isCustomRenderer = false)
    (hsp : SpansNameScopes (analysed (toGroups u.groups)) u.static)
    {f : FragOcc} (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c)
    (hr : (f.role == .pattern) = false) {l₁ l₂ : List JsBinding} {a b : JsBinding}
    (hl : ((uSyn u.groups u.syntax).declarations f.js).filter
      (fun b => b.depth > 0 && b.form != .var_) = l₁ ++ b :: l₂)
    (ha : a ∈ l₁) (hn : a.name = b.name) {k : Nat} (hk : k < (analysed (toGroups u.groups)).length)
    {d₁ d₂ : Decl} (h₁ : d₁ ∈ decls (analysed (toGroups u.groups))[k].2)
    (h₂ : d₂ ∈ decls (analysed (toGroups u.groups))[k].2) (hs₁ : d₁.sp = a.span) (hs₂ : d₂.sp = b.span)
    (hsc : d₁.scope = d₂.scope) :
    UDiag.ofBase (diag .declaration_duplicate b.span) ∈ checkUnified u c := by
  have hst : (uSt u.groups u.syntax u.static).declScope a.span =
      (uSt u.groups u.syntax u.static).declScope b.span := by
    rw [← hs₁, ← hs₂]
    exact (derived_declScope_iff _ u.syntax u.static hsp hk hk h₁ h₂).mpr ⟨rfl, hsc⟩
  have hm : diag .declaration_duplicate b.span ∈ check (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c :=
    check_function_duplicate _ _ _ c f hf hr hl ha hn hst
  exact checkUnified_check_errors u c hcr _ hm rfl

end SvelteStatic.Unified
