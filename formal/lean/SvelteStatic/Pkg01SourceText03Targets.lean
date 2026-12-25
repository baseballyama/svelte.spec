/-
  Annex D.3 (SvelteStatic), package 01-source-text-03: what "reassigned" and "only mutated" mean on
  the syntax trees of the component (source.export.state-reassigned,
  source.export.state-module-specifier, source.export.state-not-reassigned).

  `reassigned_iff` states `Ctx.reassigned` on the roles that the analysis gives to the references.
  This module states the roles on the structure of the trees, with no reference to the analysis:

  * `targets e`: the identifiers that the node `e` by itself assigns, without those of its parts:
    the identifier of `=` or of a compound assignment, the identifier of `++` and `--`, the
    identifiers of a destructuring pattern and those of the head of a `for`-`in` or `for`-`of`
    statement. A member expression has none (`member_no_target`);
  * `Writes b e i`: a node that stands in `e`, at any depth, assigns the identifier `i`;
  * `walk_writes`: the analysis gives the role of an assignment or of an update to exactly these
    identifiers.

  `written_reassigned` and `reassigned_written` connect this to the check of a component, and
  `mutated_accepted` is source.export.state-not-reassigned on the trees.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-imports-exports).
-/
import SvelteStatic.Pkg01SourceText03
import SvelteStatic.Pkg03Scoping01Denote
import SvelteStatic.Pkg05DerivedEffects01Model

namespace SvelteStatic.Pkg01SourceText03

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows
open SvelteStatic.Pkg03Scoping01 (Stands parts calls calls_parts mem_walk parts_lt isDecl
  mem_walkList withModuleSnippets groupFor_analysed)
open SvelteStatic.Pkg05DerivedEffects01 (boundIds boundIdsL)

/-! ## The targets on the tree -/

/-- The operand of a compound assignment or of an update expression, if it is an identifier
    (ECMA-262 AssignmentTargetType). -/
def simpleTarget : Es → List (String × Span)
  | .ident n s => [(n, s)]
  | _ => []

/-- The identifiers that a node by itself assigns (source.export.state-reassigned; ECMA-262
    AssignmentExpression, UpdateExpression, ForIn/OfStatement, DestructuringAssignmentTarget). An
    object or array pattern that stands where an expression does is the target of a destructuring
    assignment. -/
def targets : Es → List (String × Span)
  | .assign op t _ _ => if op == "=" then boundIds t else simpleTarget t
  | .update t _ => simpleTarget t
  | .forInOf _ l _ _ _ => boundIds l
  | .objectPat ps _ | .arrayPat ps _ => boundIdsL ps
  | _ => []

/-- A node that stands in `e`, at any depth and outside the binding patterns, assigns the
    identifier `i` (source.export.state-reassigned: "reassigned anywhere"). -/
def Writes (b : Bool) (e : Es) (i : String × Span) : Prop :=
  ∃ e', Stands b e false e' ∧ i ∈ targets e'

/-- **A write to a property assigns no variable** (source.export.state-not-reassigned): the
    assignment or the update of a member expression, whatever its object is, has no target. -/
theorem member_no_target (op : String) (o v : Es) (p : List Es) (k : Key) (s s' : Span) :
    targets (.assign op (.member o p k s) v s') = [] ∧ targets (.update (.member o p k s) s') = [] := by
  constructor
  · by_cases h : (op == "=") = true
    · simp [targets, h, boundIds]
    · simp [targets, h, simpleTarget]
  · rfl

/-- A member expression is no element of a destructuring pattern that assigns a variable either
    (source.export.state-not-reassigned). -/
theorem member_no_element (o : Es) (p : List Es) (k : Key) (s : Span) :
    boundIds (.member o p k s) = [] := by simp [boundIds]

theorem mem_boundIdsL {es : List Es} {i : String × Span} :
    i ∈ boundIdsL es ↔ ∃ e ∈ es, i ∈ boundIds e := by
  induction es with
  | nil => simp [boundIdsL]
  | cons e es ih => simp [boundIdsL, ih]

/-! ## The roles of the analysis -/

/-- The role of a reference that assigns: `=` or an element of a pattern, or a compound assignment
    or an update (sec-assignments). -/
def written : RefRole → Bool
  | .assign | .update => true
  | _ => false

/-- The identifiers that a node assigns because of the mode in which the analysis walks it. -/
def modeTargets : Es.Mode → Es → List (String × Span)
  | .assign _ _ _, e => boundIds e
  | .compound, e | .updateOp, e => simpleTarget e
  | _, _ => []

/-- The analysis has a reference `i` that assigns. -/
def Written (A : List Item) (i : String × Span) : Prop :=
  ∃ x ∈ refs A, written x.role = true ∧ x.name = i.1 ∧ x.sp = i.2

theorem written_iff (A : List Item) (i : String × Span) :
    Written A i ↔ ∃ r c h u p, Item.ref i.1 i.2 r c h u p ∈ A ∧ written r = true := by
  constructor
  · rintro ⟨x, hx, hr, h1, h2⟩
    exact ⟨_, _, _, _, _, h1 ▸ h2 ▸ Pkg03Scoping01.mem_refs.mp hx, hr⟩
  · rintro ⟨r, c, h, u, p, hm, hr⟩
    exact ⟨⟨_, _, r, c, h, u, p⟩, Pkg03Scoping01.mem_refs.mpr hm, hr, rfl, rfl⟩

/-- The modes in which the analysis walks an assignment target have the role of an assignment. -/
def Assigning : Es.Mode → Prop
  | .assign r _ _ => r = .assign
  | _ => True

theorem calls_assigning {m : Es.Mode} {c : Es.Ctx} {e : Es} (hm : Assigning m) :
    ∀ x ∈ calls m c e, Assigning x.1 := by
  intro x hx
  cases e with
  | varDecl k ds sp =>
    cases m <;> simp only [calls, isDecl, ↓reduceIte, Bool.false_eq_true, List.not_mem_nil,
        List.mem_flatMap] at hx <;>
      (obtain ⟨d, _, hx⟩ := hx
       split at hx <;> simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hx <;>
        first
        | (subst hx; trivial)
        | (rcases hx with rfl | ⟨_, _, rfl⟩ <;> trivial))
  | assign op t v sp =>
    by_cases h : (op == "=") = true <;>
    cases m <;> simp only [calls, isDecl, ↓reduceIte, Bool.false_eq_true, List.not_mem_nil, h,
        List.mem_cons, or_false] at hx <;>
      (rcases hx with rfl | rfl <;> first | trivial | rfl)
  | _ =>
    cases m <;> simp only [calls, isDecl, ↓reduceIte, Bool.false_eq_true, List.not_mem_nil,
        List.mem_append, List.mem_cons, List.mem_map, or_false, Es.Mode.base, List.map_append] at hx <;>
      grind [Assigning]

set_option maxHeartbeats 2000000 in
/-- The targets of a node, those that it has by itself and those of its mode, are the targets of
    the modes of its parts. -/
theorem step_targets {m : Es.Mode} (hm : Assigning m) (c : Es.Ctx) (e : Es) (i : String × Span)
    (h1 : ∀ n s, e ≠ .ident n s) :
    (i ∈ modeTargets m e ∨ (isDecl m = false ∧ i ∈ targets e)) ↔
      ∃ x ∈ calls m c e, i ∈ modeTargets x.1 x.2.2 := by
  cases e with
  | ident n s => exact absurd rfl (h1 n s)
  | varDecl k ds sp =>
    constructor
    · cases m <;> simp [modeTargets, targets, simpleTarget, boundIds]
    · rintro ⟨x, hx, h⟩
      cases m <;> simp only [calls, isDecl, ↓reduceIte, Bool.false_eq_true, List.not_mem_nil,
          List.mem_flatMap] at hx <;>
        (obtain ⟨d, _, hx⟩ := hx
         split at hx <;>
          simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hx <;>
          first
          | (subst hx; cases h)
          | (rcases hx with rfl | ⟨_, _, rfl⟩ <;> cases h))
  | assign op t v sp =>
    by_cases h : (op == "=") = true <;>
    cases m <;> simp [calls, isDecl, h, modeTargets, targets, simpleTarget, boundIds]
  | _ =>
    cases m <;> simp [calls, isDecl, modeTargets, targets, simpleTarget, boundIds, mem_boundIdsL,
      Es.Mode.base] <;> grind [modeTargets]

theorem writes_step {b : Bool} {e : Es} {i : String × Span} :
    Writes b e i ↔ (b = false ∧ i ∈ targets e) ∨ ∃ x ∈ parts b e, Writes x.1 x.2 i := by
  constructor
  · rintro ⟨e', h, hi⟩
    cases h with
    | refl => exact .inl ⟨rfl, hi⟩
    | step hp h => exact .inr ⟨_, hp, e', h, hi⟩
  · rintro (⟨rfl, hi⟩ | ⟨x, hp, e', h, hi⟩)
    · exact ⟨e, .refl _ _, hi⟩
    · exact ⟨e', .step hp h, hi⟩

/-- **What `o.k = v`, `o.k += v`, `o[p] = v`, `o.k++` and their like assign** is only what the object,
    the computed key and the value assign by themselves, never the object
    (source.export.state-not-reassigned): `s.a = 1` and `s.a.b++` do not assign `s`. -/
theorem writes_member (op : String) (o v : Es) (p : List Es) (k : Key) (s s' : Span)
    (i : String × Span) :
    (Writes false (.assign op (.member o p k s) v s') i ↔
      Writes false o i ∨ (∃ e ∈ p, Writes false e i) ∨ Writes false v i) ∧
    (Writes false (.update (.member o p k s) s') i ↔
      Writes false o i ∨ ∃ e ∈ p, Writes false e i) := by
  obtain ⟨h1, h2⟩ := member_no_target op o v p k s s'
  have hm : Writes false (.member o p k s) i ↔ Writes false o i ∨ ∃ e ∈ p, Writes false e i := by
    rw [writes_step]
    simp [parts, targets]
  constructor
  · rw [writes_step, h1]
    simp [parts, hm, or_assoc]
  · rw [writes_step, h2]
    simp [parts, hm]

/-- An identifier by itself, a read, assigns nothing (source.export.state-not-reassigned). -/
theorem writes_ident (n : String) (s : Span) (i : String × Span) :
    ¬ Writes false (.ident n s) i := by
  rw [writes_step]; simp [parts, targets]

/-- **The analysis gives the role of an assignment or of an update to exactly the identifiers that
    the tree assigns** (source.export.state-reassigned): `i` is such a reference of the walk of a
    node in a mode if and only if the mode makes it a target or a node that stands in `e` assigns
    it. -/
theorem walk_written (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx) (i : String × Span), Assigning m →
    (Written (walk m c e) i ↔ i ∈ modeTargets m e ∨ Writes (isDecl m) e i) := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c i hm
    by_cases hid : ∃ n s, e = .ident n s
    · obtain ⟨n, s, rfl⟩ := hid
      have hw : ¬ Writes (isDecl m) (.ident n s) i := by
        rw [writes_step]
        rintro (⟨_, h⟩ | ⟨x, h, _⟩)
        · cases h
        · cases hd : isDecl m <;> rw [hd] at h <;> cases h
      rw [written_iff]
      constructor
      · rintro ⟨r, c', h, u, p, hx, hr⟩
        cases m <;> simp only [walk, List.mem_singleton] at hx <;> cases hx
        · cases hr
        · exact .inl (by simp [modeTargets, boundIds])
        · split at hr <;> cases hr
        · exact .inl (by simp [modeTargets, simpleTarget])
        · exact .inl (by simp [modeTargets, simpleTarget])
      · rintro (h | h)
        · cases m with
          | assign r hd p =>
            have h : i = (n, s) := by simpa [modeTargets, boundIds] using h
            subst h
            exact ⟨r, c, hd, false, p, by simp [walk], by rw [show r = .assign from hm]; rfl⟩
          | compound | updateOp =>
            have h : i = (n, s) := by simpa [modeTargets, simpleTarget] using h
            subst h
            exact ⟨.update, c, false, false, false, by simp [walk], rfl⟩
          | _ => cases h
        · exact absurd h hw
    · have hne : ∀ n s, e ≠ .ident n s := fun n s h => hid ⟨n, s, h⟩
      have h1 : Written (walk m c e) i ↔ ∃ x ∈ calls m c e, Written (walk x.1 x.2.1 x.2.2) i := by
        simp only [written_iff]
        constructor
        · rintro ⟨r, c', h, u, p, hx, hr⟩
          rcases (mem_walk m c e _).2 hx with ho | ⟨x, hc, hx⟩
          · have := ho.1 _ _ _ _ _ _ _ rfl
            exfalso
            cases e with
            | ident n s => exact hne n s rfl
            | exportNamed ls sp =>
              cases m <;> simp only [walk, List.not_mem_nil, List.mem_flatMap] at hx <;>
                (obtain ⟨y, _, hy⟩ := hx
                 split at hy
                 · cases List.mem_singleton.mp hy; cases hr
                 · cases hy)
            | _ => cases hd : isDecl m <;> rw [hd] at this <;> cases this
          · exact ⟨x, hc, r, c', h, u, p, hx, hr⟩
        · rintro ⟨x, hc, r, c', h, u, p, hx, hr⟩
          exact ⟨r, c', h, u, p, (mem_walk m c e _).1 ⟨x, hc, hx⟩, hr⟩
      rw [h1, writes_step, ← or_assoc, step_targets hm c e i hne, ← calls_parts m c e]
      constructor
      · rintro ⟨x, hx, h⟩
        have hp : (isDecl x.1, x.2.2) ∈ parts (isDecl m) e := by
          rw [← calls_parts m c]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
        rcases (ih x.2.2 (parts_lt hp) x.1 x.2.1 i (calls_assigning hm x hx)).mp h with h | h
        · exact .inl ⟨x, hx, h⟩
        · exact .inr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, h⟩
      · intro h
        have : ∃ x ∈ calls m c e, i ∈ modeTargets x.1 x.2.2 ∨ Writes (isDecl x.1) x.2.2 i := by
          rcases h with ⟨x, hx, h⟩ | ⟨_, hy, h⟩
          · exact ⟨x, hx, .inl h⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact ⟨x, hx, .inr h⟩
        obtain ⟨x, hx, h⟩ := this
        have hp : (isDecl x.1, x.2.2) ∈ parts (isDecl m) e := by
          rw [← calls_parts m c]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
        exact ⟨x, hx, (ih x.2.2 (parts_lt hp) x.1 x.2.1 i (calls_assigning hm x hx)).mpr h⟩

/-- The references of the statements of a script, or of a template expression, that assign. -/
theorem analyze_written (roots : List Es) (i : String × Span) :
    Written (analyze roots) i ↔ ∃ r ∈ roots, Writes false r i := by
  have h : Written (analyze roots) i ↔ ∃ r ∈ roots, Written (walk .expr Es.Ctx.root r) i := by
    simp only [written_iff, analyze, mem_walkList]
    constructor
    · rintro ⟨r, c, h, u, p, ⟨e, he, hx⟩, hr⟩; exact ⟨e, he, r, c, h, u, p, hx, hr⟩
    · rintro ⟨e, he, r, c, h, u, p, hx, hr⟩; exact ⟨r, c, h, u, p, ⟨e, he, hx⟩, hr⟩
  rw [h]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [walk_written r .expr Es.Ctx.root i trivial]
  exact ⟨fun h => h.elim (fun h => by cases h) id, .inr⟩

/-! ## Reassigned bindings of a component -/

/-- The fragment `f` of the component is analysed: `g` is the group of syntax trees that covers it
    (sec-annex-d-static-es). -/
def Analysed (u : UInput) (f : FragOcc) (g : Group) : Prop :=
  ∃ e A, u.syntax.fragment? f.js = some e ∧
    groupFor (analysed (toGroups u.groups)) e.span = some (g, A)

/-- The input has the syntax trees of the JavaScript of the component: every fragment that has
    references is analysed, and no two references of a group have the same position
    (sec-annex-d-static-es). `treesOk` decides it. -/
def TreesOk (u : UInput) (c : Component) : Prop :=
  (∀ f ∈ fragOccs (uSt u.groups u.syntax u.static) c,
    (uSyn u.groups u.syntax).references f.js = [] ∨ ∃ g, Analysed u f g) ∧
  ∀ g ∈ toGroups u.groups, ((refs (analyze g.roots)).map (fun x => (x.sp.start, x.sp.stop))).Nodup

/-- The decision of `TreesOk`, which `check-exports` gives for its input. -/
def treesOk (u : UInput) (c : Component) : Bool :=
  (fragOccs (uSt u.groups u.syntax u.static) c).all (fun f =>
    ((uSyn u.groups u.syntax).references f.js).isEmpty ||
      ((u.syntax.fragment? f.js).bind (fun e =>
        groupFor (analysed (toGroups u.groups)) e.span)).isSome) &&
  (toGroups u.groups).all (fun g =>
    decide (((refs (analyze g.roots)).map (fun x => (x.sp.start, x.sp.stop))).Nodup))

theorem treesOk_iff (u : UInput) (c : Component) : treesOk u c = true ↔ TreesOk u c := by
  unfold treesOk TreesOk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_iff]
  refine and_congr (forall_congr' fun f => imp_congr_right fun _ => or_congr Iff.rfl ?_) Iff.rfl
  unfold Analysed
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨g, A⟩, h⟩
    obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨g, e, A, h1, h2⟩
  · rintro ⟨g, e, A, h1, h2⟩
    exact ⟨(g, A), Option.bind_eq_some_iff.mpr ⟨e, h1, h2⟩⟩

/-- **The program assigns the binding `b`** (source.export.state-reassigned: "reassigned anywhere in
    the component"): in a statement of either script or in a fragment of the template, a node at any
    depth, also in a nested function, assigns an identifier `n` (`Writes`), which no declaration
    inside the fragment declares for it and which resolves to `b` in the scope of the fragment
    (sec-resolvebinding). -/
def AssignedIn (u : UInput) (c : Component) (b : Binding) : Prop :=
  ∃ f ∈ fragOccs (uSt u.groups u.syntax u.static) c, ∃ g, Analysed u f g ∧
    ∃ r ∈ g.roots, ∃ n sp, Writes false r (n, sp) ∧ within f.js.span sp = true ∧
      (∃ x ∈ refs (analyze g.roots), x.name = n ∧ x.sp = sp ∧
        isFreeIn (decls (analyze g.roots)) f.js.span x = true) ∧
      ∃ b', resolve (withModuleSnippets (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) c f).env n = some b' ∧ sameBinding b b' = true

/-- The expression of a `bind:` directive, or the name of a shorthand one, is an identifier that
    resolves to `b` (source.export.state-reassigned). -/
def BoundIn (u : UInput) (c : Component) (b : Binding) : Prop :=
  ∃ d ∈ (u.ctx c).binds, ∃ n sp b', (u.ctx c).bindTarget d.d = .ident n sp ∧
    resolve d.env n = some b' ∧ sameBinding b b' = true

theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by cases hx
  | a :: l, h, x, hx, y, hy, he => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with hx' | hx' <;> rcases List.mem_cons.mp hy with hy' | hy'
    · rw [hx', hy']
    · exact absurd (List.mem_map.mpr ⟨y, hy', by rw [← he, hx']⟩) h1
    · exact absurd (List.mem_map.mpr ⟨x, hx', by rw [he, hy']⟩) h1
    · exact nodup_map_inj h2 x hx' y hy' he

theorem nameRefs_read {v : FragVisit} {r : RefOcc} (h : r ∈ nameRefs v) : r.ref.role = .read := by
  unfold nameRefs at h
  obtain ⟨n, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · rename_i e
    rcases List.mem_append.mp h with h | h
    · split at h
      · rw [List.mem_singleton] at h; subst h; rfl
      · cases h
    · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
      split at h
      · split at h
        · rw [List.mem_singleton] at h; subst h; rfl
        · rw [List.mem_singleton] at h; subst h; rfl
        · rw [List.mem_singleton] at h; subst h; rfl
        · rw [List.mem_singleton] at h; subst h; rfl
        · rw [List.mem_singleton] at h; subst h; rfl
        all_goals first
          | (split at h
             · rw [List.mem_singleton] at h; subst h; rfl
             · cases h)
          | cases h
      · cases h
  · cases h

/-- **"Reassigned anywhere in the component" on the syntax trees** (source.export.state-reassigned,
    source.export.state-module-specifier): the check takes a binding for reassigned if and only if
    a node of the program assigns it (`AssignedIn`) or a `bind:` directive binds it (`BoundIn`). A
    write to a property is neither, whatever its form is (`member_no_target`,
    `member_no_element`). -/
theorem reassigned_trees (u : UInput) (c : Component) (ht : TreesOk u c) (b : Binding) :
    (u.ctx c).reassigned b = true ↔ AssignedIn u c b ∨ BoundIn u c b := by
  obtain ⟨hcov, hdis⟩ := ht
  rw [reassigned_iff]
  refine or_congr ?_ Iff.rfl
  have hwr : ∀ r : RefRole, (r = .assign ∨ r = .update) ↔ written r = true := by
    intro r; cases r <;> decide
  have hrefs : (u.ctx c).refs = refOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c :=
    rfl
  rw [hrefs]
  constructor
  · rintro ⟨r, hr, hrole, b', hb, hs⟩
    rw [hwr] at hrole
    unfold refOccs at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨jr, hj, rfl⟩ := List.mem_map.mp hr
      have hjs : (withModuleSnippets (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
          c f).js = f.js := by unfold withModuleSnippets; split <;> rfl
      have hj : jr ∈ (uSyn u.groups u.syntax).references (withModuleSnippets
        (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c f).js := hj
      rw [hjs] at hj
      rcases hcov f hf with h0 | ⟨g, e, A, he, hg⟩
      · rw [h0] at hj; cases hj
      · have hj : jr ∈ fragReferences A f.js.span := by
          have := derived_references (an := analysed (toGroups u.groups)) he hg
          rw [← this]; exact hj
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
        obtain ⟨hx, hx2⟩ := List.mem_filter.mp hx
        rw [Bool.and_eq_true] at hx2
        rw [(groupFor_analysed hg).2] at hx hx2
        obtain ⟨r, hr, hw⟩ := (analyze_written g.roots (x.name, x.sp)).mp ⟨x, hx, hrole, rfl, rfl⟩
        exact ⟨f, hf, g, ⟨e, A, he, hg⟩, r, hr, x.name, x.sp, hw, hx2.1, ⟨x, hx, rfl, rfl, hx2.2⟩,
          b', hb, hs⟩
    · obtain ⟨v, _, hr⟩ := List.mem_flatMap.mp hr
      rw [nameRefs_read hr] at hrole; cases hrole
  · rintro ⟨f, hf, g, ⟨e, A, he, hg⟩, r, hr, n, sp, hw, hin, ⟨x, hx, rfl, rfl, hfree⟩, b', hb, hs⟩
    obtain ⟨y, hy, hrole, h1, h2⟩ := (analyze_written g.roots (x.name, x.sp)).mpr ⟨r, hr, hw⟩
    obtain rfl : y = x := nodup_map_inj (hdis g (groupFor_analysed hg).1) y hy x hx
      (by dsimp only at h2 ⊢; rw [h2])
    refine ⟨⟨jsRefOf f.js.span y, withModuleSnippets (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) c f⟩, ?_, (hwr _).mpr hrole, b', hb, hs⟩
    unfold refOccs
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, ?_⟩)
    refine List.mem_map.mpr ⟨jsRefOf f.js.span y, ?_, rfl⟩
    have hjs : (withModuleSnippets (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        c f).js = f.js := by unfold withModuleSnippets; split <;> rfl
    show _ ∈ (uSyn u.groups u.syntax).references (withModuleSnippets
      (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c f).js
    rw [hjs]
    have := derived_references (an := analysed (toGroups u.groups)) he hg
    rw [show (uSyn u.groups u.syntax).references f.js = _ from this, (groupFor_analysed hg).2]
    exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hx, by simp [hin, hfree]⟩, rfl⟩

/-- **Exported state on the syntax trees** (source.export.state-reassigned,
    source.export.state-module-specifier): `state_iff` with `reassigned_trees`. In runes mode,
    `state_invalid_export` is reported exactly at a state variable that an exported variable
    declaration declares, or at an export specifier of the module script without a `from` clause that
    names a state variable, if a node of the program assigns the variable or a `bind:` directive
    binds it. -/
theorem state_trees_iff (u : UInput) (c : Component) (sp : Span) (hm : modeOf u c = .runes)
    (ht : TreesOk u c) :
    ReportedAt u c .state_invalid_export sp ↔
      (∃ b, ExportedVariable c b ∧ IsState (u.ctx c) b = true ∧
        (AssignedIn u c b ∨ BoundIn u c b) ∧ b.span = sp) ∨
      (∃ s b, ModuleSpecifier c s ∧ (moduleFrame c).lookup s.localName = some b ∧
        IsState (u.ctx c) b = true ∧ (AssignedIn u c b ∨ BoundIn u c b) ∧ s.span = sp) := by
  rw [state_iff u c sp hm]
  simp only [reassigned_trees u c ht]

/-- **A state variable whose properties only are assigned can be exported**
    (source.export.state-not-reassigned): if no node of the program assigns an exported state
    variable and no `bind:` directive binds it, `state_invalid_export` is not reported, whatever the
    program does to its properties: a write to a property is no target of `Writes`
    (`member_no_target`, `member_no_element`), and `bind:value={s.a}` does not bind `s`. -/
theorem mutated_accepted (u : UInput) (c : Component) (hm : modeOf u c = .runes)
    (ht : TreesOk u c)
    (h : ∀ b, (ExportedVariable c b ∨
        ∃ s, ModuleSpecifier c s ∧ (moduleFrame c).lookup s.localName = some b) →
      IsState (u.ctx c) b = true → ¬ AssignedIn u c b ∧ ¬ BoundIn u c b) (sp : Span) :
    ¬ ReportedAt u c .state_invalid_export sp := by
  rw [state_trees_iff u c sp hm ht]
  rintro (⟨b, h1, h2, h3, _⟩ | ⟨s, b, h1, h4, h2, h3, _⟩)
  · exact h3.elim (h b (.inl h1) h2).1 (h b (.inl h1) h2).2
  · exact h3.elim (h b (.inr ⟨s, h1, h4⟩) h2).1 (h b (.inr ⟨s, h1, h4⟩) h2).2

end SvelteStatic.Pkg01SourceText03
