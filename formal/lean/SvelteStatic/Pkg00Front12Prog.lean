/-
  Annex D.5 (SvelteStatic), package 00-front-12: the compile errors that are decided on the
  ECMAScript trees of a program (a component or a Svelte module), with the conditions of the
  clauses: assignments (sec-assignments-early-errors), exported state and derived variables, default
  exports, the target of `$props()` and the state fields of classes.
-/
import SvelteStatic.Pkg03Scoping03Component
import SvelteStatic.Pkg04State02Free
import SvelteStatic.Pkg04State04Reqs
import SvelteStatic.Pkg06Props03Errors

namespace SvelteStatic.Pkg00Front12

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Pkg03Scoping03 (Assigns assignedNames checkedNames assignments diagsOf codeOf
  formOf AssignKind BForm)

/-- `Forbids runes k checked B c`: an assignment of the kind `k` to a name whose binding has the form
    `B` is the error `c` (sec-assignments-early-errors). `checked` tells that the name is outside
    rest elements and defaults. -/
inductive Forbids (runes : Bool) : AssignKind → Prop → BForm → Code → Prop
  /-- scope.assign.const, scope.assign.import -/
  | assign {checked : Prop} : checked → Forbids runes .expr checked .constant .constant_assignment
  /-- scope.assign.bind-const -/
  | bind {checked : Prop} : checked → Forbids runes .bind checked .constant .constant_binding
  /-- props.id.assignment -/
  | propsId {k : AssignKind} {checked : Prop} : runes = true →
      Forbids runes k checked .propsId .constant_assignment
  /-- each.item.assign-in-runes -/
  | eachItem {k : AssignKind} {checked : Prop} : runes = true →
      Forbids runes k checked .eachItem .each_item_invalid_assignment
  /-- snippet.parameter-assign -/
  | snippetParam {k : AssignKind} {checked : Prop} :
      Forbids runes k checked .snippetParam .snippet_parameter_assignment

theorem codeOf_iff {runes : Bool} {k : AssignKind} {P : Prop} [Decidable P] {B : BForm} {c : Code} :
    codeOf runes k (decide P) B = some c ↔ Forbids runes k P B c := by
  constructor
  · intro h
    cases B <;> cases k <;> cases runes <;> by_cases hP : P <;> simp [codeOf, hP] at h <;>
      first
        | contradiction
        | (subst h; first | exact .assign hP | exact .bind hP | exact .propsId rfl
                          | exact .eachItem rfl | exact .snippetParam)
        | skip
  · intro h
    cases h with
    | assign h => simp [codeOf, h]
    | bind h => simp [codeOf, h]
    | propsId h => simp [codeOf, h]
    | eachItem h => simp [codeOf, h]
    | snippetParam => simp [codeOf]

/-- The name at the span `s` is a reference that ResolveBinding resolves to the declaration `d`
    (sec-resolvebinding). -/
def Refers (p : Prog) (s : Span) (d : Decl) : Prop :=
  ∃ r ∈ p.sites, r.sp = s ∧ p.resolve r = some d

theorem lookup_refers {p : Prog} (hw : p.ok = true) {s : Span} {d : Decl} :
    p.lookup s = some d ↔ Refers p s d := by
  constructor
  · intro h
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have h3 := List.find?_some h1
    exact ⟨r, List.mem_of_find?_eq_some h1, by simpa using h3, h2⟩
  · rintro ⟨r, hr, rfl, h⟩
    rw [lookup_site hw hr]; exact h

/-- The diagnostics of the program `pa` of the assignments (with the names that the template
    declares), and of the program `pc` of the scripts and template expressions. -/
def progDiags (opt : Option Bool) (runes : Bool) (keys : List Pkg06Props03.KeyEntry) (pa pc : Prog) :
    List UDiag :=
  (assignments pa).flatMap (diagsOf runes pa) ++
  Pkg04State02.exportDiags pc ++ pc.exportDiags ++
  ((Pkg06Props03.propsTargets pc).flatMap (Pkg06Props03.targetDiags keys) ++
    Pkg06Props03.memberDiags pc) ++
  if Pkg04State04.runesMode opt pc then Pkg04State04.classDiags pc else []

/-- The compile errors of a program. -/
inductive ProgErr (opt : Option Bool) (runes : Bool) (keys : List Pkg06Props03.KeyEntry)
    (pa pc : Prog) : UCode → Prop
  /-- sec-assignments-early-errors: a name of an assignment, an update or a `bind:` target denotes a
      declaration that cannot be assigned -/
  | assignment {k : AssignKind} {t : Es} {n : String} {s : Span} {d : Decl} {c : Code} :
      Assigns pa k t → (n, s) ∈ assignedNames t → Refers pa s d →
      Forbids runes k ((n, s) ∈ checkedNames t) (formOf pa d) c →
      ProgErr opt runes keys pa pc (.base c)
  /-- state.export -/
  | exportState {s : Span} {d : Decl} : (s, some d) ∈ pc.exports → Pkg04State02.IsStateCall pc d.init →
      Pkg04State02.Reassigned pc d.sp → ProgErr opt runes keys pa pc (.base .state_invalid_export)
  /-- derived.export -/
  | exportDerived {s : Span} {d : Decl} : (s, some d) ∈ pc.exports → IsDerivedCall pc d.init →
      ProgErr opt runes keys pa pc (.base .derived_invalid_export)
  /-- source.script.default-export -/
  | defaultExport {s : Span} : s ∈ pc.illegalDefaults →
      ProgErr opt runes keys pa pc (.base .module_illegal_default_export)
  /-- props.target: neither an identifier nor an object pattern -/
  | propsTarget {f k t rest} : Pkg06Props03.PropsDecl pc f k t rest → (¬ ∃ n b, t = .ident n b) →
      (¬ ∃ ps sp, t = .objectPat ps sp) →
      ProgErr opt runes keys pa pc (.base .props_invalid_identifier)
  /-- props.target.pattern: a computed key or a nested pattern -/
  | propsPattern {f k ps sp rest ke v s} : Pkg06Props03.PropsDecl pc f k (.objectPat ps sp) rest →
      .property ke v s ∈ ps → (ke ≠ [] ∨ ¬ Pkg06Props03.ElementIsIdent v) →
      ProgErr opt runes keys pa pc (.base .props_invalid_pattern)
  /-- props.reserved-name: a key that starts with `$$` -/
  | propsKey {f k ps sp rest v s key r} : Pkg06Props03.PropsDecl pc f k (.objectPat ps sp) rest →
      .property [] v s ∈ ps → Pkg06Props03.keyAt keys s = some key →
      (Pkg06Props03.propNameOf key).toList = '$' :: '$' :: r →
      ProgErr opt runes keys pa pc (.base .props_illegal_name)
  /-- props.reserved-name: a member of the props object that starts with `$$` -/
  | propsMember {f anc n o k s r b} : Occ pc f (.member (.ident n o) [] (.name k) s) anc →
      k.toList = '$' :: '$' :: r → Denotes pc o b → Pkg06Props03.ObjectBinding pc b →
      ProgErr opt runes keys pa pc (.base .props_illegal_name)
  /-- state.field.duplicate-member, state.field.duplicate-member-constructor -/
  | classMember {ms sp} : Pkg04State04.RunesClass opt pc ms sp →
      (Pkg04State04.Conflict pc ms ∨ Pkg04State04.CtorConflict pc ms) →
      ProgErr opt runes keys pa pc (.es .duplicate_class_field)
  /-- state.field.duplicate -/
  | stateField {ms sp s} : Pkg04State04.RunesClass opt pc ms sp → Pkg04State04.Twice pc ms s →
      ProgErr opt runes keys pa pc (.es .state_field_duplicate)
  /-- state.field.invalid-assignment, state.field.invalid-assignment-field -/
  | early {ms sp s} : Pkg04State04.RunesClass opt pc ms sp → (∀ d, ¬ Pkg04State04.Twice pc ms d) →
      (Pkg04State04.EarlyAssign pc ms s ∨ Pkg04State04.EarlyField pc ms s) →
      ProgErr opt runes keys pa pc (.es .state_field_invalid_assignment)

theorem assign_iff {runes : Bool} {p : Prog} (hw : p.ok = true) {k : UCode} :
    (∃ s, (⟨k, s⟩ : UDiag) ∈ (assignments p).flatMap (diagsOf runes p)) ↔
      ∃ c a t n s d, k = .base c ∧ Assigns p a t ∧ (n, s) ∈ assignedNames t ∧ Refers p s d ∧
        Forbids runes a ((n, s) ∈ checkedNames t) (formOf p d) c := by
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨⟨a, t⟩, ha, h⟩ := List.mem_flatMap.mp h
    unfold diagsOf at h
    obtain ⟨⟨n, s'⟩, hn, h⟩ := List.mem_filterMap.mp h
    obtain ⟨c, h', h2⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨d, hd, h''⟩ := Option.bind_eq_some_iff.mp h'
    cases h2
    refine ⟨c, a, t, n, s', d, rfl, Pkg03Scoping03.mem_assignments.mp ha, hn, (lookup_refers hw).mp hd, ?_⟩
    rw [← codeOf_iff, ← h'']
    congr 1
  · rintro ⟨c, a, t, n, s, d, rfl, ha, hn, hd, h⟩
    refine ⟨s, List.mem_flatMap.mpr ⟨⟨a, t⟩, Pkg03Scoping03.mem_assignments.mpr ha, ?_⟩⟩
    unfold diagsOf
    refine List.mem_filterMap.mpr ⟨(n, s), hn, Option.map_eq_some_iff.mpr ⟨c, ?_, rfl⟩⟩
    refine Option.bind_eq_some_iff.mpr ⟨d, (lookup_refers hw).mpr hd, ?_⟩
    rw [← codeOf_iff] at h
    rw [← h]
    congr 1

theorem class_iff {opt : Option Bool} {p : Prog} {k : UCode} :
    (∃ s, (⟨k, s⟩ : UDiag) ∈ if Pkg04State04.runesMode opt p then Pkg04State04.classDiags p else []) ↔
      ∃ ms sp, Pkg04State04.RunesClass opt p ms sp ∧
        ∃ s, (⟨k, s⟩ : UDiag) ∈ Pkg04State04.classErrors p ms sp := by
  unfold Pkg04State04.RunesClass
  constructor
  · rintro ⟨s, h⟩
    split at h
    · rename_i hr
      obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
      split at h
      · exact ⟨_, _, ⟨hr, _, _, _, hx⟩, s, h⟩
      · cases h
    · cases h
  · rintro ⟨ms, sp, ⟨hr, d, nm, sup, hx⟩, s, h⟩
    refine ⟨s, ?_⟩
    rw [ite_eq_left hr]
    exact List.mem_flatMap.mpr ⟨_, hx, h⟩

/-- **The errors of a program are exactly those of the clauses**, code by code. -/
theorem prog_iff {opt : Option Bool} {runes : Bool} {keys : List Pkg06Props03.KeyEntry} {pa pc : Prog}
    (ha : pa.ok = true) (hc : pc.ok = true) {k : UCode} :
    (∃ s, (⟨k, s⟩ : UDiag) ∈ progDiags opt runes keys pa pc) ↔ ProgErr opt runes keys pa pc k := by
  unfold progDiags
  constructor
  · rintro ⟨s, h⟩
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · obtain ⟨c, a, t, n, s, d, rfl, h1, h2, h3, h4⟩ := (assign_iff ha).mp ⟨s, h⟩
            exact .assignment h1 h2 h3 h4
          · obtain ⟨rfl, d, h1, h2, h3⟩ := Pkg04State02.mem_exportDiags.mp h
            exact .exportState h1 (Pkg04State02.isStateInit_iff.mp h2)
              ((Pkg04State02.isReassigned_iff hc).mp h3)
        · rcases mem_exportDiags.mp h with ⟨rfl, d, h1, h2⟩ | ⟨rfl, h1⟩
          · exact .exportDerived h1 (isDerivedInit_iff.mp h2)
          · exact .defaultExport h1
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
          obtain ⟨f, vk, rest, hd⟩ := Pkg06Props03.mem_propsTargets.mp ht
          rcases Pkg06Props03.mem_targetDiags.mp h with ⟨rfl, h1, h2, _⟩ |
            ⟨ps, sp, ke, v, rfl, h1, ⟨rfl, h2⟩ | ⟨rfl, rfl, key, h2, r, h3⟩⟩
          · exact .propsTarget hd h1 h2
          · exact .propsPattern hd h1 h2
          · exact .propsKey hd h1 h2 h3
        · obtain ⟨rfl, f, anc, n, o, key, h1, ⟨r, h2⟩, b, h3, h4⟩ := (Pkg06Props03.mem_memberDiags hc).mp h
          exact .propsMember h1 h2 h3 h4
    · obtain ⟨ms, sp, hr, s, h⟩ := class_iff.mp ⟨s, h⟩
      obtain ⟨c, hk, h1⟩ := Pkg04State04.classErrors_code h
      dsimp only at h1
      subst h1
      rcases hk with rfl | rfl | rfl
      · exact .classMember hr (Pkg04State04.duplicated_iff'.mp (Pkg04State04.dup_class_iff.mp h).2)
      · exact .stateField hr (Pkg04State04.state_dup_iff.mp h)
      · have h := Pkg04State04.invalid_iff.mp h
        exact .early hr h.1 h.2
  · intro h
    cases h with
    | assignment h1 h2 h3 h4 =>
      obtain ⟨s, h⟩ := (assign_iff ha).mpr ⟨_, _, _, _, _, _, rfl, h1, h2, h3, h4⟩
      exact ⟨s, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ h)))⟩
    | exportState h1 h2 h3 =>
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (Pkg04State02.mem_exportDiags.mpr ⟨rfl, _, h1,
          Pkg04State02.isStateInit_iff.mpr h2, (Pkg04State02.isReassigned_iff hc).mpr h3⟩))))⟩
    | exportDerived h1 h2 =>
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (mem_exportDiags.mpr (.inl ⟨rfl, _, h1, isDerivedInit_iff.mpr h2⟩))))⟩
    | defaultExport h1 =>
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (mem_exportDiags.mpr (.inr ⟨rfl, h1⟩))))⟩
    | propsTarget h1 h2 h3 =>
      exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_, Pkg06Props03.mem_propsTargets.mpr ⟨_, _, _, h1⟩,
          Pkg06Props03.mem_targetDiags.mpr (.inl ⟨rfl, h2, h3, rfl⟩)⟩)))⟩
    | propsPattern h1 h2 h3 =>
      exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_, Pkg06Props03.mem_propsTargets.mpr ⟨_, _, _, h1⟩,
          Pkg06Props03.mem_targetDiags.mpr (.inr ⟨_, _, _, _, rfl, h2, .inl ⟨rfl, h3⟩⟩)⟩)))⟩
    | propsKey h1 h2 h3 h4 =>
      exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_, Pkg06Props03.mem_propsTargets.mpr ⟨_, _, _, h1⟩,
          Pkg06Props03.mem_targetDiags.mpr
            (.inr ⟨_, _, _, _, rfl, h2, .inr ⟨rfl, rfl, _, h3, _, h4⟩⟩)⟩)))⟩
    | propsMember h1 h2 h3 h4 =>
      exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        ((Pkg06Props03.mem_memberDiags hc).mpr ⟨rfl, _, _, _, _, _, h1, ⟨_, h2⟩, _, h3, h4⟩)))⟩
    | classMember h1 h2 =>
      obtain ⟨s, h⟩ := class_iff.mpr ⟨_, _, h1, _, Pkg04State04.dup_class_iff.mpr
        ⟨rfl, Pkg04State04.duplicated_iff'.mpr h2⟩⟩
      exact ⟨s, List.mem_append_right _ h⟩
    | stateField h1 h2 =>
      obtain ⟨s, h⟩ := class_iff.mpr ⟨_, _, h1, _, Pkg04State04.state_dup_iff.mpr h2⟩
      exact ⟨s, List.mem_append_right _ h⟩
    | early h1 h2 h3 =>
      obtain ⟨s, h⟩ := class_iff.mpr ⟨_, _, h1, _, Pkg04State04.invalid_iff.mpr ⟨h2, h3⟩⟩
      exact ⟨s, List.mem_append_right _ h⟩

end SvelteStatic.Pkg00Front12
