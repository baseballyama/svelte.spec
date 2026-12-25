/-
  Annex D.5 (SvelteStatic), package 03-scoping-03: AssignedNames as a relation, its behavior under
  TypeScript erasure, and the walk of the scope analysis at the target of an assignment: every
  assigned name is a reference of the program, resolved from the scope of the assignment
  (sec-assignednames, scope.assign.patterns, sec-resolvebinding).
-/
import SvelteStatic.Pkg03Scoping03

namespace SvelteStatic.Pkg03Scoping03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## AssignedNames, step by step -/

/-- `AssignedName n s w t` (sec-assignednames): the identifier `n` at the span `s` is an assigned name
    of the target `t`; `w` is whether it is inside a rest element or a destructuring default of `t`
    (scope.assign.patterns). -/
inductive AssignedName (n : String) (s : Span) : Bool → Es → Prop
  /-- Step 1. -/
  | ident : AssignedName n s false (.ident n s)
  /-- Step 2: a TypeScript wrapper around one expression. -/
  | wrapper {w : Bool} {ty : String} {e : Es} {sp : Span} : ty ∈ tsWrappers → AssignedName n s w e →
      AssignedName n s w (.node ty [e] sp)
  /-- Step 3: an element of an array pattern. -/
  | element {w : Bool} {e : Es} {es : List Es} {sp : Span} : e ∈ es → AssignedName n s w e →
      AssignedName n s w (.arrayPat es sp)
  /-- Step 4: a property or the rest element of an object pattern. -/
  | member {w : Bool} {e : Es} {ps : List Es} {sp : Span} : e ∈ ps → AssignedName n s w e →
      AssignedName n s w (.objectPat ps sp)
  /-- Step 4: the value of a property. -/
  | property {w : Bool} {ke : List Es} {v : Es} {sp : Span} : AssignedName n s w v →
      AssignedName n s w (.property ke v sp)
  /-- Step 5: the argument of a rest element. -/
  | rest {w : Bool} {a : Es} {sp : Span} : AssignedName n s w a → AssignedName n s true (.rest a sp)
  /-- Step 6: the target of a destructuring default. -/
  | default {w : Bool} {t v : Es} {sp : Span} : AssignedName n s w t →
      AssignedName n s true (.defaultVal t v sp)

mutual

theorem assigned_of_mem {n : String} {s : Span} : ∀ (t : Es), (n, s) ∈ assignedNames t →
    ∃ w, AssignedName n s w t
  | .ident n' s', h => by
    simp only [assignedNames, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, .ident⟩
  | .node ty ks sp, h => by
    match ks, h with
    | [], h => simp [assignedNames] at h
    | [e], h =>
      simp only [assignedNames] at h
      split at h
      · rename_i ht
        obtain ⟨w, h⟩ := assigned_of_mem e h
        exact ⟨w, .wrapper (by simpa using ht) h⟩
      · cases h
    | _ :: _ :: _, h => simp [assignedNames] at h
  | .arrayPat es sp, h => by
    obtain ⟨e, he, w, h⟩ := assignedL_of_mem es (by simpa [assignedNames] using h)
    exact ⟨w, .element he h⟩
  | .objectPat es sp, h => by
    obtain ⟨e, he, w, h⟩ := assignedL_of_mem es (by simpa [assignedNames] using h)
    exact ⟨w, .member he h⟩
  | .property ke v sp, h => by
    obtain ⟨w, h⟩ := assigned_of_mem v (by simpa [assignedNames] using h)
    exact ⟨w, .property h⟩
  | .rest a sp, h => by
    obtain ⟨w, h⟩ := assigned_of_mem a (by simpa [assignedNames] using h)
    exact ⟨_, .rest h⟩
  | .defaultVal t v sp, h => by
    obtain ⟨w, h⟩ := assigned_of_mem t (by simpa [assignedNames] using h)
    exact ⟨_, .default h⟩
  | .leaf .., h | .lit .., h | .call .., h | .new .., h | .member .., h | .assign .., h
  | .update .., h | .await .., h | .func .., h | .cls .., h | .field .., h | .method .., h
  | .staticBlock .., h | .varDecl .., h | .declarator .., h | .block .., h | .forStmt .., h
  | .forInOf .., h | .catchClause .., h | .switchStmt .., h | .labeled .., h | .importDecl .., h
  | .exportNamed .., h => by simp [assignedNames] at h

theorem assignedL_of_mem {n : String} {s : Span} : ∀ (es : List Es), (n, s) ∈ assignedNamesL es →
    ∃ e ∈ es, ∃ w, AssignedName n s w e
  | [], h => by simp [assignedNamesL] at h
  | e :: es, h => by
    simp only [assignedNamesL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨w, h⟩ := assigned_of_mem e h
      exact ⟨e, List.mem_cons_self, w, h⟩
    · obtain ⟨e', he, h⟩ := assignedL_of_mem es h
      exact ⟨e', List.mem_cons_of_mem _ he, h⟩

end

mutual

theorem checked_of_mem {n : String} {s : Span} : ∀ (t : Es), (n, s) ∈ checkedNames t →
    AssignedName n s false t
  | .ident n' s', h => by
    simp only [checkedNames, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .ident
  | .node ty ks sp, h => by
    match ks, h with
    | [], h => simp [checkedNames] at h
    | [e], h =>
      simp only [checkedNames] at h
      split at h
      · rename_i ht
        exact .wrapper (by simpa using ht) (checked_of_mem e h)
      · cases h
    | _ :: _ :: _, h => simp [checkedNames] at h
  | .arrayPat es sp, h => by
    obtain ⟨e, he, h⟩ := checkedL_of_mem es (by simpa [checkedNames] using h)
    exact .element he h
  | .objectPat es sp, h => by
    obtain ⟨e, he, h⟩ := checkedL_of_mem es (by simpa [checkedNames] using h)
    exact .member he h
  | .property ke v sp, h => .property (checked_of_mem v (by simpa [checkedNames] using h))
  | .rest .., h | .defaultVal .., h
  | .leaf .., h | .lit .., h | .call .., h | .new .., h | .member .., h | .assign .., h
  | .update .., h | .await .., h | .func .., h | .cls .., h | .field .., h | .method .., h
  | .staticBlock .., h | .varDecl .., h | .declarator .., h | .block .., h | .forStmt .., h
  | .forInOf .., h | .catchClause .., h | .switchStmt .., h | .labeled .., h | .importDecl .., h
  | .exportNamed .., h => by simp [checkedNames] at h

theorem checkedL_of_mem {n : String} {s : Span} : ∀ (es : List Es), (n, s) ∈ checkedNamesL es →
    ∃ e ∈ es, AssignedName n s false e
  | [], h => by simp [checkedNamesL] at h
  | e :: es, h => by
    simp only [checkedNamesL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨e, List.mem_cons_self, checked_of_mem e h⟩
    · obtain ⟨e', he, h⟩ := checkedL_of_mem es h
      exact ⟨e', List.mem_cons_of_mem _ he, h⟩

end

theorem mem_assignedNamesL {x : String × Span} {es : List Es} :
    x ∈ assignedNamesL es ↔ ∃ e ∈ es, x ∈ assignedNames e := by
  induction es with
  | nil => simp [assignedNamesL]
  | cons e es ih => simp [assignedNamesL, ih]

theorem mem_checkedNamesL {x : String × Span} {es : List Es} :
    x ∈ checkedNamesL es ↔ ∃ e ∈ es, x ∈ checkedNames e := by
  induction es with
  | nil => simp [checkedNamesL]
  | cons e es ih => simp [checkedNamesL, ih]

/-- **[scope.assign.patterns]** `assignedNames` computes AssignedNames (sec-assignednames): an
    identifier is in it if and only if the steps of the algorithm reach it, at any depth of nested
    patterns, inside rest elements and defaults included. -/
theorem mem_assignedNames_iff {n : String} {s : Span} {t : Es} :
    (n, s) ∈ assignedNames t ↔ ∃ w, AssignedName n s w t := by
  refine ⟨assigned_of_mem t, ?_⟩
  rintro ⟨w, h⟩
  induction h with
  | ident => simp [assignedNames]
  | wrapper ht _ ih => simpa [assignedNames, ht] using ih
  | element he _ ih | member he _ ih =>
    simp only [assignedNames]; exact mem_assignedNamesL.mpr ⟨_, he, ih⟩
  | property _ ih | rest _ ih | default _ ih => simpa [assignedNames] using ih

/-- **[scope.assign.patterns]** `checkedNames`: the names that the steps reach without a rest element
    and without a destructuring default: the target itself, every element of an array pattern and
    the value of every property of an object pattern, recursively. -/
theorem mem_checkedNames_iff {n : String} {s : Span} {t : Es} :
    (n, s) ∈ checkedNames t ↔ AssignedName n s false t := by
  refine ⟨checked_of_mem t, fun h => ?_⟩
  generalize hw : false = w at h
  induction h with
  | ident => simp [checkedNames]
  | wrapper ht _ ih => simpa [checkedNames, ht] using ih hw
  | element he _ ih | member he _ ih =>
    simp only [checkedNames]; exact mem_checkedNamesL.mpr ⟨_, he, ih hw⟩
  | property _ ih => simpa [checkedNames] using ih hw
  | rest => cases hw
  | default => cases hw

theorem checked_assigned {x : String × Span} {t : Es} (h : x ∈ checkedNames t) :
    x ∈ assignedNames t := mem_assignedNames_iff.mpr ⟨_, mem_checkedNames_iff.mp h⟩

/-! ## TypeScript erasure -/

mutual

/-- Step 2 of AssignedNames agrees with TypeScript erasure (ts.erase.static): the assigned names of
    the erased target are those of the target. -/
theorem assignedNames_erase : ∀ t : Es, assignedNames (erase t) = assignedNames t
  | .node ty ks sp => by
    match ks with
    | [] => simp [erase, eraseL, assignedNames]
    | [e] =>
      by_cases h : ty ∈ tsWrappers
      · simpa [erase, assignedNames, h] using assignedNames_erase e
      · simp [erase, assignedNames, h]
    | _ :: _ :: _ => simp [erase, eraseL, assignedNames]
  | .arrayPat es _ | .objectPat es _ => by
    simpa [erase, assignedNames] using assignedNamesL_erase es
  | .property _ v _ => by simpa [erase, assignedNames] using assignedNames_erase v
  | .rest v _ => by simpa [erase, assignedNames] using assignedNames_erase v
  | .defaultVal v _ _ => by simpa [erase, assignedNames] using assignedNames_erase v
  | .ident .. | .leaf .. | .lit .. | .call .. | .new .. | .member .. | .assign .. | .update ..
  | .await .. | .func .. | .cls .. | .field .. | .method .. | .staticBlock .. | .varDecl ..
  | .declarator .. | .block .. | .forStmt .. | .forInOf .. | .catchClause .. | .switchStmt ..
  | .labeled .. | .importDecl .. | .exportNamed .. => by simp [erase, assignedNames]

theorem assignedNamesL_erase : ∀ es : List Es, assignedNamesL (eraseL es) = assignedNamesL es
  | [] => by simp [eraseL]
  | e :: es => by simp [eraseL, assignedNamesL, assignedNames_erase e, assignedNamesL_erase es]

end

mutual

/-- As `assignedNames_erase`, for the names of scope.assign.patterns. -/
theorem checkedNames_erase : ∀ t : Es, checkedNames (erase t) = checkedNames t
  | .node ty ks sp => by
    match ks with
    | [] => simp [erase, eraseL, checkedNames]
    | [e] =>
      by_cases h : ty ∈ tsWrappers
      · simpa [erase, checkedNames, h] using checkedNames_erase e
      · simp [erase, checkedNames, h]
    | _ :: _ :: _ => simp [erase, eraseL, checkedNames]
  | .arrayPat es _ | .objectPat es _ => by
    simpa [erase, checkedNames] using checkedNamesL_erase es
  | .property _ v _ => by simpa [erase, checkedNames] using checkedNames_erase v
  | .rest .. | .defaultVal ..
  | .ident .. | .leaf .. | .lit .. | .call .. | .new .. | .member .. | .assign .. | .update ..
  | .await .. | .func .. | .cls .. | .field .. | .method .. | .staticBlock .. | .varDecl ..
  | .declarator .. | .block .. | .forStmt .. | .forInOf .. | .catchClause .. | .switchStmt ..
  | .labeled .. | .importDecl .. | .exportNamed .. => by simp [erase, checkedNames]

theorem checkedNamesL_erase : ∀ es : List Es, checkedNamesL (eraseL es) = checkedNamesL es
  | [] => by simp [eraseL]
  | e :: es => by simp [eraseL, checkedNamesL, checkedNames_erase e, checkedNamesL_erase es]

end

mutual

/-- The names of a binding pattern are those of the erased pattern (ts.erase.static). -/
theorem boundIds_erase {x : String × Span} : ∀ t : Es, x ∈ boundIds t → x ∈ boundIds (erase t)
  | .arrayPat es _, h | .objectPat es _, h => by
    simpa [erase, boundIds] using boundIdsL_erase es (by simpa [boundIds] using h)
  | .property _ v _, h | .rest v _, h | .defaultVal v _ _, h => by
    simpa [erase, boundIds] using boundIds_erase v (by simpa [boundIds] using h)
  | .ident .., h => by simpa [erase] using h
  | .node .., h | .leaf .., h | .lit .., h | .call .., h | .new .., h | .member .., h
  | .assign .., h | .update .., h | .await .., h | .func .., h | .cls .., h | .field .., h
  | .method .., h | .staticBlock .., h | .varDecl .., h | .declarator .., h | .block .., h
  | .forStmt .., h | .forInOf .., h | .catchClause .., h | .switchStmt .., h | .labeled .., h
  | .importDecl .., h | .exportNamed .., h => by simp [boundIds] at h

theorem boundIdsL_erase {x : String × Span} : ∀ es : List Es, x ∈ boundIdsL es →
    x ∈ boundIdsL (eraseL es)
  | [], h => by simp [boundIdsL] at h
  | e :: es, h => by
    simp only [boundIdsL, eraseL, List.mem_append] at h ⊢
    exact h.imp (boundIds_erase e) (boundIdsL_erase es)

end

/-! ## The references at the target -/

mutual

/-- The analysis records every assigned name of a target as a reference in the context in which it
    reads the target (sec-identifier-resolution, sec-assignednames). -/
theorem sw_assigned {n : String} {s : Span} : ∀ (t : Es) (m : SMode) (st : List RefStep)
    (par : SParent) (c : Es.Ctx), m ≠ .decl → (n, s) ∈ assignedNames t →
    ∃ r ∈ sw m st par c t, r.name = n ∧ r.sp = s ∧ r.ctx = c
  | .ident n' s', m, st, par, c, hm, h => by
    simp only [assignedNames, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨n, s, c, st, par⟩, by cases m <;> simp_all [sw], rfl, rfl, rfl⟩
  | .node ty ks sp, m, st, par, c, hm, h => by
    match ks, h with
    | [], h => simp [assignedNames] at h
    | [e], h =>
      simp only [assignedNames] at h
      split at h
      · obtain ⟨r, hr, h'⟩ := sw_assigned e .expr [] (stmtNodeParent (par.here st) ty) c (by simp) h
        exact ⟨r, by cases m <;> simp_all [sw, swList], h'⟩
      · cases h
    | _ :: _ :: _, h => simp [assignedNames] at h
  | .arrayPat es sp, m, st, par, c, hm, h => by
    obtain ⟨r, hr, h'⟩ := swList_assigned es m.pat .other c
      (by cases m <;> simp_all [SMode.pat]) (by simpa [assignedNames] using h)
    exact ⟨r, by simpa [sw] using hr, h'⟩
  | .objectPat es sp, m, st, par, c, hm, h => by
    obtain ⟨r, hr, h'⟩ := swList_assigned es m.pat (par.propsOf m) c
      (by cases m <;> simp_all [SMode.pat]) (by simpa [assignedNames] using h)
    exact ⟨r, by simpa [sw] using hr, h'⟩
  | .property ke v sp, m, st, par, c, hm, h => by
    obtain ⟨r, hr, h'⟩ := sw_assigned v m [] (par.valueOf m) c hm (by simpa [assignedNames] using h)
    exact ⟨r, by simp only [sw]; exact List.mem_append_right _ hr, h'⟩
  | .rest a sp, m, st, par, c, hm, h => by
    obtain ⟨r, hr, h'⟩ := sw_assigned a m [] .other c hm (by simpa [assignedNames] using h)
    exact ⟨r, by simpa [sw] using hr, h'⟩
  | .defaultVal t v sp, m, st, par, c, hm, h => by
    obtain ⟨r, hr, h'⟩ := sw_assigned t m [] .other c hm (by simpa [assignedNames] using h)
    exact ⟨r, by simp only [sw]; exact List.mem_append_left _ hr, h'⟩
  | .leaf .., _, _, _, _, _, h | .lit .., _, _, _, _, _, h | .call .., _, _, _, _, _, h
  | .new .., _, _, _, _, _, h | .member .., _, _, _, _, _, h | .assign .., _, _, _, _, _, h
  | .update .., _, _, _, _, _, h | .await .., _, _, _, _, _, h | .func .., _, _, _, _, _, h
  | .cls .., _, _, _, _, _, h | .field .., _, _, _, _, _, h | .method .., _, _, _, _, _, h
  | .staticBlock .., _, _, _, _, _, h | .varDecl .., _, _, _, _, _, h
  | .declarator .., _, _, _, _, _, h | .block .., _, _, _, _, _, h | .forStmt .., _, _, _, _, _, h
  | .forInOf .., _, _, _, _, _, h | .catchClause .., _, _, _, _, _, h
  | .switchStmt .., _, _, _, _, _, h | .labeled .., _, _, _, _, _, h
  | .importDecl .., _, _, _, _, _, h | .exportNamed .., _, _, _, _, _, h => by
    simp [assignedNames] at h

/-- `sw_assigned` for the elements of a pattern. -/
theorem swList_assigned {n : String} {s : Span} : ∀ (es : List Es) (m : SMode) (par : SParent)
    (c : Es.Ctx), m ≠ .decl → (n, s) ∈ assignedNamesL es →
    ∃ r ∈ swList m par c es, r.name = n ∧ r.sp = s ∧ r.ctx = c
  | [], _, _, _, _, h => by simp [assignedNamesL] at h
  | e :: es, m, par, c, hm, h => by
    simp only [assignedNamesL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨r, hr, h'⟩ := sw_assigned e m [] par c hm h
      exact ⟨r, by simp only [swList]; exact List.mem_append_left _ hr, h'⟩
    · obtain ⟨r, hr, h'⟩ := swList_assigned es m par c hm h
      exact ⟨r, by simp only [swList]; exact List.mem_append_right _ hr, h'⟩

end

/-! ## The assignments of a program -/

/-- An assignment of the program of kind `k` to the target `t` (sec-assignments), on the syntax: an
    assignment expression with any operator or an update expression anywhere in a tree, the head of a
    `for`-`in` or `for`-`of` statement anywhere in a tree, or the expression of a `bind:`
    directive. -/
def Assigns (p : Prog) : AssignKind → Es → Prop
  | .expr, t => ∃ f x anc, Occ p f x anc ∧ ((∃ op v sp, x = .assign op t v sp) ∨ ∃ sp, x = .update t sp)
  | .head, t => ∃ f aw r b sp anc, Occ p f (.forInOf aw t r b sp) anc
  | .bind, t => ∃ f ∈ p.frags, f.role = .bind ∧ f.root = t

theorem mem_assignments {p : Prog} {k : AssignKind} {t : Es} :
    ⟨k, t⟩ ∈ assignments p ↔ Assigns p k t := by
  unfold assignments
  simp only [List.mem_append, List.mem_filterMap, Pkg05DerivedEffects01.mem_nodes_iff]
  constructor
  · rintro (⟨x, ⟨f, anc, h⟩, hx⟩ | ⟨f, hf, hx⟩)
    · unfold assignmentOf at hx
      split at hx <;> cases hx
      · exact ⟨f, _, anc, h, .inl ⟨_, _, _, rfl⟩⟩
      · exact ⟨f, _, anc, h, .inr ⟨_, rfl⟩⟩
      · exact ⟨f, _, _, _, _, anc, h⟩
    · split at hx
      · rename_i hr; cases hx; exact ⟨f, hf, hr, rfl⟩
      · cases hx
  · intro h
    cases k with
    | expr =>
      obtain ⟨f, x, anc, h, ⟨op, v, sp, rfl⟩ | ⟨sp, rfl⟩⟩ := h
      · exact .inl ⟨_, ⟨f, anc, h⟩, rfl⟩
      · exact .inl ⟨_, ⟨f, anc, h⟩, rfl⟩
    | head =>
      obtain ⟨f, aw, r, b, sp, anc, h⟩ := h
      exact .inl ⟨_, ⟨f, anc, h⟩, rfl⟩
    | bind =>
      obtain ⟨f, hf, hr, rfl⟩ := h
      exact .inr ⟨f, hf, by rw [ite_eq_left hr]⟩

/-- An assignment of a program is, erased, an assignment of the erased program
    (ts.erase.static). -/
theorem Assigns.erase {p : Prog} {k : AssignKind} {t : Es} (h : Assigns p k t) :
    Assigns p.erase k (erase t) := by
  cases k with
  | expr =>
    obtain ⟨f, x, anc, h, ⟨op, v, sp, rfl⟩ | ⟨sp, rfl⟩⟩ := h
    · exact ⟨_, _, _, h.erase, .inl ⟨op, Pkg05DerivedEffects01.erase v, sp, by
        simp [Pkg05DerivedEffects01.erase]⟩⟩
    · exact ⟨_, _, _, h.erase, .inr ⟨sp, by simp [Pkg05DerivedEffects01.erase]⟩⟩
  | head =>
    obtain ⟨f, aw, r, b, sp, anc, h⟩ := h
    have h := h.erase
    simp only [Pkg05DerivedEffects01.erase] at h
    exact ⟨_, _, _, _, _, _, h⟩
  | bind =>
    obtain ⟨f, hf, hr, rfl⟩ := h
    exact ⟨_, erase_frag hf, hr, rfl⟩

/-- **The names of one assignment are references of the program, resolved from one scope**
    (sec-assignments-early-errors: "ResolveBinding(id, the scope of the assignment)"). -/
theorem assigned_sites {p : Prog} (hw : p.ok = true) {k : AssignKind} {t : Es}
    (h : Assigns p k t) : ∃ c : Es.Ctx, ∀ n s, (n, s) ∈ assignedNames t →
      ∃ r ∈ p.sites, r.name = n ∧ r.sp = s ∧ r.ctx = c := by
  have key : ∀ {f x anc} {Q : PPos}, Occ p f x anc → Q.sites ⊆ f.sites → ∀ {n s} {c : Es.Ctx},
      (∃ r ∈ Q.sites, r.name = n ∧ r.sp = s ∧ r.ctx = c) →
      ∃ r ∈ p.sites, r.name = n ∧ r.sp = s ∧ r.ctx = c :=
    fun ho hs _ _ _ ⟨r, hr, h⟩ => ⟨r, List.mem_flatMap.mpr ⟨_, ho.1, hs hr⟩, h⟩
  cases k with
  | expr =>
    obtain ⟨f, x, anc, ho, hx⟩ := h
    obtain ⟨Q, hQ, hsub, hinv⟩ := reach hw ho (.inr (by rcases hx with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp))
    cases Q with
    | decl k c e =>
      obtain ⟨_, _, _, h1⟩ := hinv.2.2.2
      simp only [PPos.e] at hQ
      rcases hx with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rw [hQ] at h1 <;> cases h1
    | node m st par c e =>
      simp only [PPos.e] at hQ
      have hm : m ≠ .decl := by
        rintro rfl
        have := hinv.1
        rcases hx with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [PPos.mode, PPos.e, hQ, wf] at this
      refine ⟨c, fun n s hn => key ho hsub ?_⟩
      obtain ⟨r, hr, h'⟩ := sw_assigned t .assign [] .other c (by simp) hn
      refine ⟨r, ?_, h'⟩
      rcases hx with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> subst hQ <;> cases m <;>
        first | exact absurd rfl hm | (simp only [PPos.sites, sw]; first | exact hr | exact List.mem_append_left _ hr)
  | head =>
    obtain ⟨f, aw, rt, b, sp, anc, ho⟩ := h
    obtain ⟨Q, hQ, hsub, hinv⟩ := reach hw ho (.inr (by simp))
    cases Q with
    | decl k c e =>
      obtain ⟨_, _, _, h1⟩ := hinv.2.2.2
      simp only [PPos.e] at hQ
      rw [hQ] at h1; cases h1
    | node m st par c e =>
      simp only [PPos.e] at hQ
      subst hQ
      have hm : m ≠ .decl := by
        rintro rfl
        have := hinv.1
        simp [PPos.mode, PPos.e, wf] at this
      refine ⟨c.push ⟨sp, .forScope⟩, fun n s hn => key ho hsub ?_⟩
      obtain ⟨r, hr, h'⟩ := sw_assigned t .assign [] .other (c.push ⟨sp, .forScope⟩) (by simp) hn
      refine ⟨r, ?_, h'⟩
      cases m <;> first
        | exact absurd rfl hm
        | (simp only [PPos.sites, sw]
           exact List.mem_append_left _ (List.mem_append_left _ hr))
  | bind =>
    obtain ⟨f, hf, hr, rfl⟩ := h
    refine ⟨f.ctx, fun n s hn => ?_⟩
    obtain ⟨r, h1, h'⟩ := sw_assigned f.root .expr [] .other f.ctx (by simp) hn
    exact ⟨r, List.mem_flatMap.mpr ⟨f, hf, by simpa [Frag.sites, hr, Role.smode] using h1⟩, h'⟩

end SvelteStatic.Pkg03Scoping03
