/-
  Annex D.5 (SvelteStatic), package 03-scoping-03: the early errors of sec-assignments-early-errors,
  for every program (component or Svelte module) that `checkAssign` accepts as input:
  scope.assign.const, scope.assign.import, scope.assign.binding-const, scope.assign.each-item,
  scope.assign.snippet-param, scope.assign.props-id, scope.assign.patterns, scope.assign.allowed.
-/
import SvelteStatic.Pkg03Scoping03Walk

namespace SvelteStatic.Pkg03Scoping03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## Declarations on the syntax -/

/-- An initializer is a rune call `$props.id(...)` (sec-props-id). -/
def IsPropsIdCall (p : Prog) (i : List Es) : Prop :=
  ∃ s m args o cs, i = [.call (.member (.ident "$props" s) [] (.name "id") m) args o cs] ∧
    p.runeAt s = true

theorem isPropsIdInit_iff {p : Prog} {i : List Es} : isPropsIdInit p i = true ↔ IsPropsIdCall p i := by
  unfold isPropsIdInit
  constructor
  · intro h
    split at h
    · exact ⟨_, _, _, _, _, rfl, h⟩
    · cases h
  · rintro ⟨s, m, args, o, cs, rfl, h⟩; exact h

/-- `DeclAt p B n b`: the name `n` at the span `b` is declared in the program, by a declaration for
    which sec-assignments-early-errors gives the form `B`. Read on the syntax trees and on the
    roles of the fragments (sec-template-declarations):

    * `constant`: a `const` declaration, in a script or a declaration tag, at any depth
      (scope.assign.const); an import (scope.assign.import); a template pattern whose names are
      constants (a `{@const}` tag, an each index, a `{:then}` value, a `{:catch}` error, a `let:`
      directive; `TemplateDecl.declAt` says which roles these have);
    * `eachItem`: an each context pattern; `snippetParam`: the parameters of a snippet block;
    * `propsId`: a `let` or `var` declarator with the initializer `$props.id()`;
    * `free`: any other `let` or `var` declarator, a function or class declaration, a parameter of a
      function or `catch` clause, and the name of a snippet block (scope.assign.allowed). -/
inductive DeclAt (p : Prog) : BForm → String → Span → Prop
  | constVar {f : Frag} {n : String} {b : Span} {i anc : List Es} :
      DeclaredVar p f n b .const_ i anc → DeclAt p .constant n b
  | import_ {f : Frag} {n : String} {b : Span} {src : String} {specs : List (Ident × Bool)}
      {im : List String} {sp : Span} {anc : List Es} :
      Occ p f (.importDecl src specs im sp) anc → (⟨n, b⟩, false) ∈ specs → DeclAt p .constant n b
  | constPattern {f : Frag} {n : String} {b : Span} :
      f ∈ p.frags → f.role = .pattern .const_ → (n, b) ∈ boundIds f.root → DeclAt p .constant n b
  | eachItem {f : Frag} {n : String} {b : Span} :
      f ∈ p.frags → f.role = .pattern .let_ → (n, b) ∈ boundIds f.root → DeclAt p .eachItem n b
  | snippetParam {f : Frag} {n : String} {b : Span} : f ∈ p.frags → f.role = .pattern .parameter →
      (n, b) ∈ boundIds f.root → DeclAt p .snippetParam n b
  | propsId {f : Frag} {n : String} {b : Span} {k : VarKind} {i anc : List Es} :
      DeclaredVar p f n b k i anc → k ≠ .const_ → IsPropsIdCall p i → DeclAt p .propsId n b
  | otherVar {f : Frag} {n : String} {b : Span} {k : VarKind} {i anc : List Es} :
      DeclaredVar p f n b k i anc → k ≠ .const_ → ¬ IsPropsIdCall p i → DeclAt p .free n b
  | fn {f : Frag} {n : String} {b : Span} {nm : List Ident} {ps body : List Es} {eb : Bool}
      {sp : Span} {anc : List Es} :
      Occ p f (.func .declaration nm ps body eb sp) anc → ⟨n, b⟩ ∈ nm → DeclAt p .free n b
  | class_ {f : Frag} {n : String} {b : Span} {nm : List Ident} {sup ms : List Es} {sp : Span}
      {anc : List Es} : Occ p f (.cls true nm sup ms sp) anc → ⟨n, b⟩ ∈ nm → DeclAt p .free n b
  | param {f : Frag} {n : String} {b : Span} {k : FnKind} {nm : List Ident} {ps body : List Es}
      {eb : Bool} {sp : Span} {anc : List Es} :
      Occ p f (.func k nm ps body eb sp) anc → (n, b) ∈ boundIdsL ps → DeclAt p .free n b
  | catchParam {f : Frag} {n : String} {b : Span} {ps body : List Es} {sp : Span} {anc : List Es} :
      Occ p f (.catchClause ps body sp) anc → (n, b) ∈ boundIdsL ps → DeclAt p .free n b
  | snippetName {f : Frag} {n : String} {b : Span} : f ∈ p.frags → f.role = .pattern .function_ →
      (n, b) ∈ boundIds f.root → DeclAt p .free n b

/-! ## The declarations that the analysis records -/

/-- The derived `==` of declaration forms is equality. -/
theorem form_beq (a b : DeclForm) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl

theorem ok_parts {p : Prog} (h : okInput p = true) : p.ok = true ∧
    ∀ s ∈ treeIds p, s ∉ patternIds p .let_ ∧ s ∉ patternIds p .parameter := by
  simp only [okInput, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun s hs => ?_⟩
  have := h.2 s hs
  rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, spanIn_iff, List.mem_append, not_or] at this
  exact this

theorem mem_patternIds {p : Prog} {g : DeclForm} {b : Span} : b ∈ patternIds p g ↔
    ∃ f ∈ p.frags, f.role = .pattern g ∧ ∃ n, (n, b) ∈ boundIds f.root := by
  simp only [patternIds, List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, h⟩
    split at h
    · rename_i hr
      obtain ⟨⟨n, _⟩, h1, rfl⟩ := List.mem_map.mp h
      exact ⟨f, hf, hr, n, h1⟩
    · cases h
  · rintro ⟨f, hf, hr, n, h⟩
    exact ⟨f, hf, by rw [ite_eq_left hr]; exact List.mem_map.mpr ⟨_, h, rfl⟩⟩

theorem mem_treeIds {p : Prog} {f : Frag} {x : Es} {anc : List Es} {n : String} {b : Span}
    (h : Occ p f x anc) (hb : (n, b) ∈ nodeIds x) : b ∈ treeIds p :=
  List.mem_flatMap.mpr ⟨x, Pkg05DerivedEffects01.mem_nodes_iff.mpr ⟨f, anc, h⟩,
    List.mem_map.mpr ⟨_, hb, rfl⟩⟩

/-- `walk` reads every node of the program that is neither a declarator nor an identifier in a
    position of its own, outside binding patterns (sec-scope-tree item 4). -/
theorem walk_reach {p : Prog} (hw : p.ok = true) {f : Frag} {x : Es} {anc : List Es}
    (h : Occ p f x anc) (hx : wf true x = false) (hd : ∀ t i s, x ≠ .declarator t i s) :
    ∃ m c, (∀ g i, m ≠ .decl g i) ∧ ∀ it ∈ walk m c x, it ∈ p.frags.flatMap Frag.items := by
  have hwf : wf f.role.isPattern f.root = true := by
    simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hw
    exact hw.1.1.1.1.1 f h.1
  obtain ⟨Q, hQ, hsub, hinv⟩ := wreach_aux (base := f.ctx.encl.map (·.sp)) h.2
    (.node f.role.wmode f.ctx f.root) rfl
    ⟨rfl, by
      have : isDeclMode f.role.wmode = f.role.isPattern := by cases f.role <;> rfl
      rw [this]; exact hwf, fun _ k ds s rest h => by cases h⟩
    (by cases hd : f.role.isPattern <;> rw [hd] at hwf <;> simp [hwf])
    (.inr (by rintro n s rfl; simp [wf] at hx))
  cases Q with
  | node m c e =>
    simp only [WPos.e] at hQ; subst hQ
    refine ⟨m, c, ?_, fun it hit => List.mem_flatMap.mpr ⟨f, h.1, hsub hit⟩⟩
    rintro g i rfl
    have := hinv.2.1
    rw [show isDeclMode (.decl g i) = true from rfl, hx] at this
    cases this
  | decl k c e =>
    simp only [WPos.e] at hQ; subst hQ
    obtain ⟨_, t, i, s, he, _⟩ := hinv.2
    exact absurd he (hd t i s)

theorem mem_decls {p : Prog} {n : String} {b : Span} {g : DeclForm} {c : Es.Ctx} {i : List Es}
    (h : Item.decl n b g c i ∈ p.frags.flatMap Frag.items) : ⟨n, b, g, c, i⟩ ∈ p.decls :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- The names of a template pattern are declared with the form of its role
    (sec-template-declarations). -/
theorem pattern_decl {p : Prog} {f : Frag} {g : DeclForm} {n : String} {b : Span}
    (hf : f ∈ p.frags) (hr : f.role = .pattern g) (h : (n, b) ∈ boundIds f.root) :
    ∃ d ∈ p.decls, d.name = n ∧ d.sp = b ∧ d.form = g ∧ d.init = [] := by
  obtain ⟨c, hc, _⟩ := walk_bound f.root g [] f.ctx n b h
  exact ⟨_, mem_decls (List.mem_flatMap.mpr ⟨f, hf, by rw [Frag.items, hr]; exact hc⟩),
    rfl, rfl, rfl, rfl⟩

/-- **Every declaration is recorded with its form** (sec-scope-tree, sec-template-declarations):
    for a name that the syntax declares with the form `B` (`DeclAt`), the analysis has a declaration
    at its span, and `formOf`, which the check reads, is `B`. -/
theorem DeclAt.decl {p : Prog} (hw : okInput p = true) {B : BForm} {n : String} {b : Span}
    (h : DeclAt p B n b) : ∃ d ∈ p.decls, d.name = n ∧ d.sp = b ∧ formOf p d = B := by
  obtain ⟨hok, hdis⟩ := ok_parts hw
  have hns : ∀ {g s}, s ∉ patternIds p g → spanIn s (patternIds p g) = false := fun h => by
    rw [Bool.eq_false_iff, Ne, spanIn_iff]; exact h
  have hvar : ∀ {f k i anc}, DeclaredVar p f n b k i anc →
      spanIn b (patternIds p .let_) = false ∧ spanIn b (patternIds p .parameter) = false := by
    intro f k i anc h
    obtain ⟨t, dsp, _, _, _, _, ho, hb⟩ := h
    exact (hdis b (mem_treeIds ho hb)).imp hns hns
  cases h with
  | constVar h =>
    obtain ⟨d, hd, h1, h2, h3, _⟩ := h.decl hok
    exact ⟨d, hd, h1, h2, by simp [formOf, isConst, form_beq, h3, Es.varForm]⟩
  | import_ h hs =>
    obtain ⟨m, c, hm, hsub⟩ := walk_reach hok h rfl (by simp)
    refine ⟨⟨n, b, .import_, c, []⟩, mem_decls (hsub _ ?_), rfl, rfl, rfl⟩
    cases m <;> first
      | exact absurd rfl (hm _ _)
      | (simp only [walk]; exact List.mem_map.mpr ⟨_, hs, rfl⟩)
  | constPattern hf hr hb =>
    obtain ⟨d, hd, h1, h2, h3, _⟩ := pattern_decl hf hr hb
    exact ⟨d, hd, h1, h2, by simp [formOf, isConst, form_beq, h3]⟩
  | eachItem hf hr hb =>
    obtain ⟨d, hd, h1, h2, h3, h4⟩ := pattern_decl hf hr hb
    have : spanIn d.sp (patternIds p .let_) = true :=
      spanIn_iff.mpr (mem_patternIds.mpr ⟨_, hf, hr, n, h2 ▸ hb⟩)
    exact ⟨d, hd, h1, h2, by simp [formOf, isConst, form_beq, h3, h4, this, isPropsIdInit]⟩
  | snippetParam hf hr hb =>
    obtain ⟨d, hd, h1, h2, h3, h4⟩ := pattern_decl hf hr hb
    have : spanIn d.sp (patternIds p .parameter) = true :=
      spanIn_iff.mpr (mem_patternIds.mpr ⟨_, hf, hr, n, h2 ▸ hb⟩)
    exact ⟨d, hd, h1, h2, by simp [formOf, isConst, form_beq, h3, this]⟩
  | @propsId _ _ _ k _ _ h hk hi =>
    obtain ⟨d, hd, h1, h2, h3, h4, _⟩ := h.decl hok
    refine ⟨d, hd, h1, h2, ?_⟩
    have hi := isPropsIdInit_iff.mpr hi
    cases k <;> simp_all [formOf, isConst, form_beq, Es.varForm]
  | @otherVar _ _ _ k _ _ h hk hi =>
    have hs := hvar h
    obtain ⟨d, hd, h1, h2, h3, h4, _⟩ := h.decl hok
    refine ⟨d, hd, h1, h2, ?_⟩
    have hi : isPropsIdInit p d.init = false := by
      rw [h4, Bool.eq_false_iff, Ne, isPropsIdInit_iff]; exact hi
    rw [← h2] at hs
    cases k <;> simp_all [formOf, isConst, form_beq, Es.varForm]
  | fn h hn =>
    obtain ⟨m, c, hm, hsub⟩ := walk_reach hok h rfl (by simp)
    refine ⟨⟨n, b, .function_, c, []⟩, mem_decls (hsub _ ?_), rfl, rfl, by simp [formOf, isConst, form_beq]⟩
    cases m <;> first
      | exact absurd rfl (hm _ _)
      | (simp only [walk]
         exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨_, hn, .head _⟩)))
  | class_ h hn =>
    obtain ⟨m, c, hm, hsub⟩ := walk_reach hok h rfl (by simp)
    refine ⟨⟨n, b, .class_, c, []⟩, mem_decls (hsub _ ?_), rfl, rfl, by simp [formOf, isConst, form_beq]⟩
    cases m <;> first
      | exact absurd rfl (hm _ _)
      | (simp only [walk]
         exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨_, hn, by simp⟩))))
  | @param f _ _ k nm ps body eb sp anc h hn =>
    have hs := (hdis b (mem_treeIds h hn)).imp hns hns
    obtain ⟨m, c, hm, hsub⟩ := walk_reach hok h rfl (by simp)
    obtain ⟨c', hc, _⟩ := walkList_bound ps .parameter [] (((if k == .expression && !nm.isEmpty then
      c.push ⟨sp, .fnName⟩ else c).enterFn sp (k == .arrow)).push ⟨sp, .fnParams⟩) n b hn
    refine ⟨⟨n, b, .parameter, c', []⟩, mem_decls (hsub _ ?_), rfl, rfl, by
      simp [formOf, isConst, form_beq, hs.2]⟩
    cases m <;> first
      | exact absurd rfl (hm _ _)
      | (simp only [walk]; exact List.mem_append_left _ (List.mem_append_right _ hc))
  | @catchParam f _ _ ps body sp anc h hn =>
    obtain ⟨m, c, hm, hsub⟩ := walk_reach hok h rfl (by simp)
    obtain ⟨c', hc, _⟩ := walkList_bound ps .catchParameter [] (c.push ⟨sp, .catchScope⟩) n b hn
    refine ⟨⟨n, b, .catchParameter, c', []⟩, mem_decls (hsub _ ?_), rfl, rfl, by
      simp [formOf, isConst, form_beq]⟩
    cases m <;> first
      | exact absurd rfl (hm _ _)
      | (simp only [walk]; exact List.mem_append_left _ hc)
  | snippetName hf hr hb =>
    obtain ⟨d, hd, h1, h2, h3, h4⟩ := pattern_decl hf hr hb
    exact ⟨d, hd, h1, h2, by simp [formOf, isConst, form_beq, h3]⟩

/-! ## The diagnostics of one assignment -/

section Diags

variable {p : Prog} {runes : Bool} {k : AssignKind} {t : Es} {n m : String} {s b : Span} {B : BForm}
  {ds : List UDiag}

/-- **What is reported for an assigned name, exactly.** For an assignment of the program and an
    assigned name of its target that ResolveBinding resolves to a declaration of the form `B`: the
    diagnostics of the assignment at the name are those of `codeOf`. -/
theorem diag_iff (hw : okInput p = true) (ha : Assigns p k t) (hn : (n, s) ∈ assignedNames t)
    (hd : Denotes p s b) (hb : DeclAt p B m b) {c : UCode} :
    ⟨c, s⟩ ∈ diagsOf runes p ⟨k, t⟩ ↔
      ∃ c', c = .base c' ∧ codeOf runes k (decide ((n, s) ∈ checkedNames t)) B = some c' := by
  have hok := (ok_parts hw).1
  obtain ⟨r, hr, rfl, d, hres, rfl⟩ := hd
  obtain ⟨d', hd', _, h2, h3⟩ := hb.decl hw
  obtain rfl := decl_unique hok hd' (resolveIn_mem hres) h2
  have hl : p.lookup r.sp = some d' := by rw [lookup_site hok hr, hres]
  obtain ⟨cx, hsites⟩ := assigned_sites hok ha
  have huniq : ∀ n', (n', r.sp) ∈ assignedNames t → n' = n := by
    intro n' h'
    obtain ⟨r1, hr1, h1, hs1, _⟩ := hsites _ _ h'
    obtain ⟨r2, hr2, h4, hs2, _⟩ := hsites _ _ hn
    rw [← h1, ← h4, site_unique hok hr1 hr2 (hs1.trans hs2.symm)]
  have hc : ∀ n', (checkedNames t).contains (n', r.sp) = decide ((n', r.sp) ∈ checkedNames t) := by
    intro n'; rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_eq]
  simp only [diagsOf, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨n', s'⟩, h1, c', h4, h5⟩
    simp only [UDiag.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    obtain rfl := huniq _ h1
    simp only [hl, Option.bind_some, h3, hc] at h4
    exact ⟨c', rfl, h4⟩
  · rintro ⟨c', rfl, h⟩
    exact ⟨(n, r.sp), hn, c', by simp only [hl, Option.bind_some, h3, hc]; exact h, rfl⟩

/-- An assigned name that ResolveBinding does not resolve (a global reference, or a store
    subscription) has no diagnostic. (scope.assign.allowed) -/
theorem diag_unresolved (hw : okInput p = true) (ha : Assigns p k t)
    (hn : (n, s) ∈ assignedNames t) (hd : ¬ ∃ b, Denotes p s b) {c : UCode} :
    ⟨c, s⟩ ∉ diagsOf runes p ⟨k, t⟩ := by
  have hok := (ok_parts hw).1
  obtain ⟨cx, hsites⟩ := assigned_sites hok ha
  obtain ⟨r, hr, _, rfl, _⟩ := hsites _ _ hn
  have hl : p.lookup r.sp = none := by
    rw [lookup_site hok hr]
    cases h : p.resolve r with
    | none => rfl
    | some d => exact absurd ⟨d.sp, r, hr, rfl, d, h, rfl⟩ hd
  simp only [diagsOf, List.mem_filterMap, Option.map_eq_some_iff]
  rintro ⟨⟨n', s'⟩, h1, c', h4, h5⟩
  simp only [UDiag.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  simp [hl] at h4

/-- Every diagnostic of an assignment is at an assigned name of its target. -/
theorem diag_at {c : UCode} (h : ⟨c, s⟩ ∈ diagsOf runes p ⟨k, t⟩) :
    ∃ n, (n, s) ∈ assignedNames t := by
  simp only [diagsOf, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨⟨n, s'⟩, h1, c', _, h5⟩ := h
  simp only [UDiag.mk.injEq] at h5
  exact ⟨n, h5.2 ▸ h1⟩

/-- An assigned name to which sec-assignments-early-errors applies no check: it does not resolve
    (a global reference), or it denotes a binding declared by `let`, `var` (without `$props.id()`), a
    function or class declaration, a parameter, or the name of a snippet (scope.assign.allowed). -/
def Allowed (p : Prog) (s : Span) : Prop :=
  (¬ ∃ b, Denotes p s b) ∨ ∃ b m, Denotes p s b ∧ DeclAt p .free m b

/-- An assignment whose assigned names are all allowed has no diagnostic, in either mode; a target
    that is a member expression has no assigned names at all. (scope.assign.allowed) -/
theorem allowed_diags (hw : okInput p = true) (ha : Assigns p k t)
    (h : ∀ n s, (n, s) ∈ assignedNames t → Allowed p s) : diagsOf runes p ⟨k, t⟩ = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨c, s⟩ hc
  obtain ⟨n, hn⟩ := diag_at hc
  rcases h n s hn with h | ⟨b, m, h1, h2⟩
  · exact diag_unresolved hw ha hn h hc
  · obtain ⟨c', _, h3⟩ := (diag_iff hw ha hn h1 h2).mp hc
    simp [codeOf] at h3

/-! ## The program: before the erasure -/

theorem ok_of_checkAssign (h : checkAssign runes p = .ok ds) :
    okInput p.erase = true ∧ ds = (assignments p.erase).flatMap (diagsOf runes p.erase) := by
  unfold checkAssign at h
  split at h
  · exact ⟨by assumption, by cases h; rfl⟩
  · cases h

/-- The diagnostics of a program are those of its assignments. -/
theorem mem_check (h : checkAssign runes p = .ok ds) {x : UDiag} :
    x ∈ ds ↔ ∃ k t, Assigns p.erase k t ∧ x ∈ diagsOf runes p.erase ⟨k, t⟩ := by
  obtain ⟨_, rfl⟩ := ok_of_checkAssign h
  rw [List.mem_flatMap]
  exact ⟨fun ⟨⟨k, t⟩, h1, h2⟩ => ⟨k, t, mem_assignments.mp h1, h2⟩,
    fun ⟨k, t, h1, h2⟩ => ⟨⟨k, t⟩, mem_assignments.mpr h1, h2⟩⟩

/-- `diag_iff` for an assignment of the program before the TypeScript erasure
    (ts.erase.static). -/
theorem source_diag_iff (h : checkAssign runes p = .ok ds) (ha : Assigns p k t)
    (hn : (n, s) ∈ assignedNames t) (hd : Denotes p.erase s b) (hb : DeclAt p.erase B m b)
    {c : UCode} : ⟨c, s⟩ ∈ diagsOf runes p.erase ⟨k, erase t⟩ ↔
      ∃ c', c = .base c' ∧ codeOf runes k (decide ((n, s) ∈ checkedNames t)) B = some c' := by
  rw [diag_iff (ok_of_checkAssign h).1 ha.erase (by rwa [assignedNames_erase]) hd hb,
    checkedNames_erase]

theorem reported (h : checkAssign runes p = .ok ds) (ha : Assigns p k t)
    (hn : (n, s) ∈ assignedNames t) (hd : Denotes p.erase s b) (hb : DeclAt p.erase B m b)
    {c : Code} (hc : codeOf runes k (decide ((n, s) ∈ checkedNames t)) B = some c) :
    ⟨.base c, s⟩ ∈ ds :=
  (mem_check h).mpr ⟨k, _, ha.erase, (source_diag_iff h ha hn hd hb).mpr ⟨c, rfl, hc⟩⟩

/-! ## The requirements -/

/-- **[scope.assign.const], [scope.assign.import], [scope.assign.patterns].** An assignment
    expression (with any operator) or an update expression, anywhere in the program, one of whose
    assigned names that is not inside a rest element or a default denotes a constant or an import
    (`DeclAt ... .constant`): `constant_assignment` is reported at the name, in either mode. -/
theorem assign_constant (h : checkAssign runes p = .ok ds) (ha : Assigns p .expr t)
    (hn : AssignedName n s false t) (hd : Denotes p.erase s b) (hb : DeclAt p.erase .constant m b) :
    ⟨.base .constant_assignment, s⟩ ∈ ds := by
  have hn := mem_checkedNames_iff.mpr hn
  exact reported h ha (checked_assigned hn) hd hb (by simp [codeOf, hn])

/-- **[scope.assign.binding-const].** A `bind:` directive whose expression has such a name:
    `constant_binding` is reported at the name, in either mode, and nothing else. -/
theorem bind_constant (h : checkAssign runes p = .ok ds) (ha : Assigns p .bind t)
    (hn : AssignedName n s false t) (hd : Denotes p.erase s b) (hb : DeclAt p.erase .constant m b) :
    ⟨.base .constant_binding, s⟩ ∈ ds ∧ ∀ c, ⟨c, s⟩ ∈ diagsOf runes p.erase ⟨.bind, erase t⟩ →
      c = .base .constant_binding := by
  have hn := mem_checkedNames_iff.mpr hn
  refine ⟨reported h ha (checked_assigned hn) hd hb (by simp [codeOf, hn]), fun c hc => ?_⟩
  obtain ⟨c', rfl, h1⟩ := (source_diag_iff h ha (checked_assigned hn) hd hb).mp hc
  simp [codeOf, hn] at h1
  rw [h1]

/-- **[scope.assign.each-item], [scope.assign.patterns].** In runes mode, an assignment of any kind
    (an assignment or update expression, the head of a `for`-`in` or `for`-`of` statement, a `bind:`
    directive) one of whose assigned names, at any depth of a pattern, rest elements and defaults
    included, denotes a name of an each context pattern: `each_item_invalid_assignment` is reported
    at the name. -/
theorem assign_eachItem (h : checkAssign true p = .ok ds) (ha : Assigns p k t) {w : Bool}
    (hn : AssignedName n s w t) (hd : Denotes p.erase s b) (hb : DeclAt p.erase .eachItem m b) :
    ⟨.base .each_item_invalid_assignment, s⟩ ∈ ds :=
  reported h ha (mem_assignedNames_iff.mpr ⟨w, hn⟩) hd hb rfl

/-- **[scope.assign.each-item]**, legacy mode: no diagnostic of an assignment is at such a name. -/
theorem assign_eachItem_legacy (h : checkAssign false p = .ok ds) (ha : Assigns p k t) {w : Bool}
    (hn : AssignedName n s w t) (hd : Denotes p.erase s b) (hb : DeclAt p.erase .eachItem m b)
    (c : UCode) : ⟨c, s⟩ ∉ diagsOf false p.erase ⟨k, erase t⟩ := fun hc => by
  obtain ⟨c', _, h1⟩ := (source_diag_iff h ha (mem_assignedNames_iff.mpr ⟨w, hn⟩) hd hb).mp hc
  simp [codeOf] at h1

/-- **[scope.assign.snippet-param], [scope.assign.patterns].** As `assign_eachItem`, for a parameter
    of a snippet block, in either mode: `snippet_parameter_assignment`. -/
theorem assign_snippetParam (h : checkAssign runes p = .ok ds) (ha : Assigns p k t) {w : Bool}
    (hn : AssignedName n s w t) (hd : Denotes p.erase s b)
    (hb : DeclAt p.erase .snippetParam m b) :
    ⟨.base .snippet_parameter_assignment, s⟩ ∈ ds :=
  reported h ha (mem_assignedNames_iff.mpr ⟨w, hn⟩) hd hb rfl

/-- **[scope.assign.props-id].** In runes mode, an assignment of any kind, `bind:` included, to the
    binding that a `let` or `var` declarator with the initializer `$props.id()` declares:
    `constant_assignment`. When the declaration is a `const`, `DeclAt` gives `constant`, and
    `assign_constant` and `bind_constant` apply. -/
theorem assign_propsId (h : checkAssign true p = .ok ds) (ha : Assigns p k t) {w : Bool}
    (hn : AssignedName n s w t) (hd : Denotes p.erase s b) {f : Frag} {kd : VarKind}
    {i anc : List Es} (hv : DeclaredVar p.erase f m b kd i anc) (hk : kd ≠ .const_)
    (hi : IsPropsIdCall p.erase i) : ⟨.base .constant_assignment, s⟩ ∈ ds :=
  reported h ha (mem_assignedNames_iff.mpr ⟨w, hn⟩) hd (.propsId hv hk hi) rfl

/-- **[scope.assign.props-id]**, the last sentence: a `bind:` directive to the binding of
    `$props.id()` declared with `const` is `constant_binding`. -/
theorem bind_const_propsId (h : checkAssign runes p = .ok ds) (ha : Assigns p .bind t)
    (hn : AssignedName n s false t) (hd : Denotes p.erase s b) {f : Frag} {i anc : List Es}
    (hv : DeclaredVar p.erase f m b .const_ i anc) : ⟨.base .constant_binding, s⟩ ∈ ds :=
  (bind_constant h ha hn hd (.constVar hv)).1

/-- **[scope.assign.allowed].** An assignment of any kind, in either mode, whose assigned names all
    are global references or denote bindings declared by `let`, `var`, a function or class
    declaration, a parameter or the name of a snippet, is not rejected: it has no diagnostic. -/
theorem assign_allowed (h : checkAssign runes p = .ok ds) (ha : Assigns p k t)
    (hall : ∀ n s w, AssignedName n s w t → Allowed p.erase s) :
    diagsOf runes p.erase ⟨k, erase t⟩ = [] :=
  allowed_diags (ok_of_checkAssign h).1 ha.erase (fun n s hn => by
    rw [assignedNames_erase] at hn
    obtain ⟨w, hn⟩ := mem_assignedNames_iff.mp hn
    exact hall n s w hn)

/-- **[scope.assign.allowed]**, member expressions: an assignment to a member expression, with or
    without TypeScript wrappers, whatever the object is (a constant, an import, an each item, a
    snippet parameter), has no diagnostic. -/
theorem assign_member (h : checkAssign runes p = .ok ds) (ha : Assigns p k t) {o : Es}
    {pr : List Es} {key : Key} {sp : Span} (ht : erase t = .member o pr key sp) :
    diagsOf runes p.erase ⟨k, erase t⟩ = [] :=
  assign_allowed h ha (fun n s w hn => by
    have := mem_assignedNames_iff.mpr ⟨w, hn⟩
    rw [← assignedNames_erase, ht] at this
    simp [assignedNames] at this)

/-- **[scope.assign.allowed]**, for the whole program: when every assigned name of every assignment
    is allowed, the program has no diagnostic. -/
theorem all_allowed (h : checkAssign runes p = .ok ds)
    (hall : ∀ k t n s, Assigns p.erase k t → (n, s) ∈ assignedNames t → Allowed p.erase s) :
    ds = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  obtain ⟨k, t, ha, hx⟩ := (mem_check h).mp hx
  rw [allowed_diags (ok_of_checkAssign h).1 ha (fun n s => hall k t n s ha)] at hx
  cases hx

/-- **[scope.assign.patterns]**, the exceptions: a constant or import that an assignment assigns only
    inside a rest element or a default, or in the head of a `for`-`in` or `for`-`of` statement. The
    specification leaves the error to the implementation; the model, as the reference, has no
    diagnostic. -/
theorem constant_exempt (h : checkAssign runes p = .ok ds) (ha : Assigns p k t) {w : Bool}
    (hn : AssignedName n s w t) (hx : k = .head ∨ ¬ AssignedName n s false t)
    (hd : Denotes p.erase s b) (hb : DeclAt p.erase .constant m b) (c : UCode) :
    ⟨c, s⟩ ∉ diagsOf runes p.erase ⟨k, erase t⟩ := fun hc => by
  obtain ⟨c', _, h1⟩ := (source_diag_iff h ha (mem_assignedNames_iff.mpr ⟨w, hn⟩) hd hb).mp hc
  rw [← mem_checkedNames_iff] at hx
  rcases hx with rfl | hx
  · simp [codeOf] at h1
  · simp [codeOf, hx] at h1

/-- **[scope.assign.patterns]** Every assigned name is looked up: it is a reference of the program,
    and all the names of one assignment are resolved from one scope, the scope of the
    assignment. -/
theorem names_resolved (h : checkAssign runes p = .ok ds) (ha : Assigns p k t) :
    ∃ c : Es.Ctx, ∀ n s w, AssignedName n s w t →
      ∃ r ∈ p.erase.sites, r.name = n ∧ r.sp = s ∧ r.ctx = c := by
  obtain ⟨c, hc⟩ := assigned_sites (ok_parts (ok_of_checkAssign h).1).1 ha.erase
  exact ⟨c, fun n s w hn => hc n s (by
    rw [assignedNames_erase]; exact mem_assignedNames_iff.mpr ⟨w, hn⟩)⟩

end Diags

end SvelteStatic.Pkg03Scoping03
