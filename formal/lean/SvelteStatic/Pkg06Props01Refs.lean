/-
  Annex D.5 (SvelteStatic), package 06-props-01: every call whose callee is written `$props`,
  `$props.id`, `$bindable`, `$host` or `$inspect.trace` is considered by the placement rules, unless
  its name is declared.

  The theorems of `Pkg06Props01Thm.lean` speak about the calls that `PEnv.rune` accepts. Here that
  condition is discharged on the trees: the scope analysis records a reference at the name of every
  such call (`walk_records`, `analyze_records`), so in a Svelte module the call is a rune call exactly
  when no declaration of the module is visible under its name (`moduleRuneCall_iff`), and in a
  component when it resolves to no binding (`componentRuneCall`, for the two scripts and the template).
  The trees have to be `Shaped`: a parameter, the target of a declarator and the parameter of a `catch`
  clause are binding patterns, as in every parse; the command `check-placement` evaluates it on every
  input (`shaped`).
  The file also states the positions of `$inspect.trace()` on the body of a function.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-placement).
-/
import SvelteStatic.Pkg06Props01Decl
import SvelteStatic.Pkg06Props01Scope

namespace SvelteStatic.Pkg06Props01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## Binding patterns -/

mutual

/-- A binding pattern (ECMA-262 BindingIdentifier, BindingPattern, BindingElement, BindingRestElement;
    a `leaf` is a hole of an array pattern). -/
def isBindingPat : Es → Bool
  | .ident _ _ | .leaf _ _ => true
  | .objectPat ps _ => allBindingPat ps
  | .arrayPat es _ => allBindingPat es
  | .property _ v _ => isBindingPat v
  | .defaultVal t _ _ => isBindingPat t
  | .rest a _ => isBindingPat a
  | _ => false

/-- `isBindingPat` for each node of a list. -/
def allBindingPat : List Es → Bool
  | [] => true
  | e :: es => isBindingPat e && allBindingPat es

end

theorem allBindingPat_mem {l : List Es} (h : allBindingPat l = true) {e : Es} (he : e ∈ l) :
    isBindingPat e = true := by
  induction l with
  | nil => cases he
  | cons a l ih =>
    rw [allBindingPat, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact ih h.2 he

/-- Whether an identifier is the node. -/
def isIdent : Es → Bool
  | .ident _ _ => true
  | _ => false

/-- The ECMAScript syntax that the scope analysis relies on, for one node: the parameters of a
    function and of a `catch` clause and the target of a declarator are binding patterns; the locals of
    `export { … }` are identifiers. -/
def shapedNode : Es → Bool
  | .func _ _ ps _ _ _ => allBindingPat ps
  | .declarator t _ _ => isBindingPat t
  | .catchClause ps _ _ => allBindingPat ps
  | .exportNamed ls _ => ls.all isIdent
  | _ => true

/-- `shapedNode` for every node of the trees; the command evaluates it. -/
def shaped (roots : List Es) : Bool := (roots.flatMap (occ [])).all (fun x => shapedNode x.1)

/-- Every node of the trees has the syntax that `shapedNode` describes. -/
def Shaped (roots : List Es) : Prop := ∀ x p, At roots x p → shapedNode x = true

theorem shaped_iff (roots : List Es) : shaped roots = true ↔ Shaped roots := by
  unfold shaped Shaped
  rw [List.all_eq_true]
  constructor
  · intro h x p hx; exact h (x, p) ((mem_occs_iff _ _ _).mpr hx)
  · rintro h ⟨x, p⟩ hx; exact h x p ((mem_occs_iff _ _ _).mp hx)

/-! ## The analysis records every callee -/

/-- The mode walks a binding pattern only for a binding pattern. -/
def ModeOk (m : Es.Mode) (e : Es) : Prop := (∃ f i, m = .decl f i) → isBindingPat e = true

theorem modeOk_expr (e : Es) : ModeOk .expr e := by rintro ⟨_, _, h⟩; cases h

/-- The analysis of `e` contains that of its child `y`. -/
def Contains (m : Es.Mode) (c : Es.Ctx) (e y : Es) : Prop :=
  ∃ m' c', ModeOk m' y ∧ ∀ x ∈ refs (walk m' c' y), x ∈ refs (walk m c e)

theorem refs_walkList {m : Es.Mode} {c : Es.Ctx} {l : List Es} {y : Es} (hy : y ∈ l) {x : Ref}
    (h : x ∈ refs (walk m c y)) : x ∈ refs (walkList m c l) := by
  induction l with
  | nil => cases hy
  | cons a l ih =>
    rw [walkList, refs_append, List.mem_append]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl h
    · exact .inr (ih hy)

/-- What the walk of the declarators records for each of them. -/
theorem refs_walkDecls {k : VarKind} {c : Es.Ctx} {l : List Es} {y : Es} (hy : y ∈ l) :
    (∀ x ∈ refs (walk .expr c y), x ∈ refs (walkDecls k c l)) ∨
      ∃ t i sp, y = .declarator t i sp ∧ ∀ x, (x ∈ refs (walk (.decl (Es.varForm k) i) c t) ∨
        x ∈ refs (walkList .expr c i)) → x ∈ refs (walkDecls k c l) := by
  induction l with
  | nil => cases hy
  | cons a l ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · cases y with
      | declarator t i sp =>
        refine .inr ⟨t, i, sp, rfl, fun x h => ?_⟩
        rw [walkDecls, refs_append, refs_append, List.mem_append, List.mem_append]
        exact .inl h
      | _ => refine .inl fun x h => ?_; simp only [walkDecls, refs_append, List.mem_append]; exact .inl h
    · have key : ∀ x, x ∈ refs (walkDecls k c l) → x ∈ refs (walkDecls k c (a :: l)) := by
        intro x h
        cases a <;> simp only [walkDecls, refs_append, List.mem_append] <;> exact .inr h
      rcases ih hy with h | ⟨t, i, sp, he, h⟩
      · exact .inl fun x hx => key x (h x hx)
      · exact .inr ⟨t, i, sp, he, fun x hx => key x (h x hx)⟩

theorem modeOk_base {m : Es.Mode} {e y : Es} (h : ModeOk m e)
    (hy : isBindingPat e = true → isBindingPat y = true) : ModeOk m.base y := by
  rintro ⟨f, i, hm⟩
  cases m <;> simp [Es.Mode.base] at hm
  exact hy (h ⟨_, _, rfl⟩)

theorem modeOk_of {m : Es.Mode} {y : Es} (h : isBindingPat y = true) : ModeOk m y := fun _ => h

/-- **The analysis of a node contains that of each child**, except for a variable declaration and an
    `export { … }` declaration, whose children it walks in another way. -/
theorem contains_child {m : Es.Mode} {c : Es.Ctx} {e y : Es} (hm : ModeOk m e)
    (hs : shapedNode e = true) (hv : ∀ k ds sp, e ≠ .varDecl k ds sp)
    (hx : ∀ ls sp, e ≠ .exportNamed ls sp) (hy : y ∈ Unified.children e) : Contains m c e y := by
  cases e with
  | ident _ _ | leaf _ _ | lit _ _ | importDecl _ _ _ _ => simp [Unified.children] at hy
  | varDecl k ds sp => exact absurd rfl (hv _ _ _)
  | exportNamed ls sp => exact absurd rfl (hx _ _)
  | objectPat ps sp =>
    simp only [Unified.children] at hy
    cases m <;> simp only [Contains, walk, Es.Mode.base] <;> first
      | exact ⟨_, _, modeOk_of (allBindingPat_mem (by simpa [isBindingPat] using hm ⟨_, _, rfl⟩) hy),
          fun x h => refs_walkList hy h⟩
      | exact ⟨_, _, (by rintro ⟨_, _, h⟩; cases h), fun x h => refs_walkList hy h⟩
  | arrayPat ps sp =>
    simp only [Unified.children] at hy
    cases m <;> simp only [Contains, walk, Es.Mode.base] <;> first
      | exact ⟨_, _, modeOk_of (allBindingPat_mem (by simpa [isBindingPat] using hm ⟨_, _, rfl⟩) hy),
          fun x h => refs_walkList hy h⟩
      | exact ⟨_, _, (by rintro ⟨_, _, h⟩; cases h), fun x h => refs_walkList hy h⟩
  | property ke v sp =>
    simp only [Unified.children, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
      rw [walk, refs_append, List.mem_append]; exact .inl (refs_walkList hy h)
    · refine ⟨m.base, c, modeOk_base hm (by simp [isBindingPat]), fun x h => ?_⟩
      rw [walk, refs_append, List.mem_append]; exact .inr h
  | rest a sp =>
    simp only [Unified.children, List.mem_singleton] at hy
    subst hy
    exact ⟨m.base, c, modeOk_base hm (by simp [isBindingPat]), fun x h => by rw [walk]; exact h⟩
  | defaultVal t v sp =>
    simp only [Unified.children, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · by_cases hd : ∃ f i, m = .decl f i
      · obtain ⟨f, i, rfl⟩ := hd
        refine ⟨.decl f i, { c with bindable := isBindableCall v }, modeOk_of (by simpa [isBindingPat] using hm ⟨_, _, rfl⟩), fun x h => ?_⟩
        simp only [walk, refs_append, List.mem_append]; exact .inl h
      · refine ⟨m.base, c, modeOk_base hm (by simp [isBindingPat]), fun x h => ?_⟩
        cases m <;> first
          | exact absurd ⟨_, _, rfl⟩ hd
          | (simp only [walk, refs_append, List.mem_append]; exact .inl h)
    · by_cases hd : ∃ f i, m = .decl f i
      · obtain ⟨f, i, rfl⟩ := hd
        refine ⟨.expr, { c with propsDefault := c.propsDefault || isPropsInit i }, modeOk_expr _, fun x h => ?_⟩
        simp only [walk, refs_append, List.mem_append]; exact .inr h
      · refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
        cases m <;> first
          | exact absurd ⟨_, _, rfl⟩ hd
          | (simp only [walk, refs_append, List.mem_append]; exact .inr h)
  | func k name ps b eb sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_append] at hy
    rcases hy with hy | hy
    · refine ⟨.decl .parameter [], ((if k == .expression && !name.isEmpty then c.push ⟨sp, .fnName⟩ else c).enterFn sp
        (k == .arrow)).push ⟨sp, .fnParams⟩, modeOk_of (allBindingPat_mem hs hy), fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inl (.inr (refs_walkList hy h)))
    · refine ⟨.expr, (((if k == .expression && !name.isEmpty then c.push ⟨sp, .fnName⟩ else c).enterFn sp
        (k == .arrow)).push ⟨sp, .fnParams⟩).enter
        ⟨sp, .fnBody⟩ (k == .arrow) eb, modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inr (refs_walkList hy h))
  | cls d name su ms sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_append] at hy
    refine ⟨.expr, (if !d && !name.isEmpty then c.push ⟨sp, .classScope⟩ else c).push
      ⟨sp, .classBody⟩, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk, refs_append, List.mem_append]
         exact hy.elim (fun hy => .inl (.inr (refs_walkList hy h))) (fun hy => .inr (refs_walkList hy h)))
  | declarator t i sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_cons] at hy
    rcases hy with rfl | hy
    · refine ⟨.decl .let_ i, c, modeOk_of hs, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inl h)
    · refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inr (refs_walkList hy h))
  | catchClause ps b sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_append] at hy
    rcases hy with hy | hy
    · refine ⟨.decl .catchParameter [], c.push ⟨sp, .catchScope⟩, modeOk_of (allBindingPat_mem hs hy), fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inl (refs_walkList hy h))
    · refine ⟨.expr, c.push ⟨sp, .catchScope⟩, modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inr (refs_walkList hy h))
  | member o p k sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have hr : ∀ a b, ModeOk (.memberRoot a b) y := by rintro a b ⟨_, _, h⟩; cases h
      cases m <;> simp only [Contains, walk, refs_append, List.mem_append] <;> first
        | exact absurd rfl (hd _ _)
        | exact ⟨_, _, hr _ _, fun x h => .inl h⟩
    · refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inr (refs_walkList hy h))
  | assign op t v sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · refine ⟨if op == "=" then .assign .assign false false else .compound, c, ?_, fun x h => ?_⟩
      · rintro ⟨_, _, h⟩; split at h <;> cases h
      · have h : x ∈ refs (if op == "=" then walk (.assign .assign false false) c y
            else walk .compound c y) := by split at h <;> simp_all
        cases m <;> first
          | exact absurd rfl (hd _ _)
          | (simp only [walk, refs_append, List.mem_append]; exact .inl h)
    · refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inr h)
  | update t sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_singleton] at hy
    subst hy
    refine ⟨.updateOp, c, (by rintro ⟨_, _, h⟩; cases h), fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk]; exact h)
  | forInOf aw l r b sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy
    · refine ⟨.assign .assign true false, c.push ⟨sp, .forScope⟩, (by rintro ⟨_, _, h⟩; cases h), fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inl (.inl (.inr h)))
    · refine ⟨.expr, c.push ⟨sp, .forScope⟩, modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]
           rcases hy with rfl | rfl
           · exact .inl (.inr h)
           · exact .inr h)
  | call f args o sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_cons] at hy
    rcases hy with rfl | hy
    · refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inl h)
    · refine ⟨.expr, if isTrackedRuneCallee f then Es.Ctx.tracked c f else c,
        modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inr (refs_walkList hy h))
  | switchStmt d cs sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_cons] at hy
    rcases hy with rfl | hy
    · refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inl h)
    · refine ⟨.expr, c.push ⟨sp, .switchScope⟩,
        modeOk_expr _, fun x h => ?_⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inr (refs_walkList hy h))
  | new f args sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_cons] at hy
    refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk, refs_append, List.mem_append]
         rcases hy with rfl | hy
         · exact .inl (.inr h)
         · exact .inr (refs_walkList hy h))
  | forStmt hds b sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_append, List.mem_singleton] at hy
    refine ⟨.expr, c.push ⟨sp, .forScope⟩, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk, refs_append, List.mem_append]
         rcases hy with hy | rfl
         · exact .inl (refs_walkList hy h)
         · exact .inr h)
  | method kd s k ke f sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_append, List.mem_singleton] at hy
    refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk, refs_append, List.mem_append]
         rcases hy with hy | rfl
         · exact .inl (refs_walkList hy h)
         · exact .inr h)
  | field s k ke v sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_append] at hy
    refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk, refs_append, List.mem_append]
         exact hy.elim (fun hy => .inl (refs_walkList hy h)) (fun hy => .inr (refs_walkList hy h)))
  | await a sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_singleton] at hy
    subst hy
    refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk, refs_append, List.mem_append]; exact .inr h)
  | labeled dl b sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children, List.mem_singleton] at hy
    subst hy
    refine ⟨.expr, c.label dl sp, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk, refs_append, List.mem_append]; exact .inr h)
  | node _ ks _ =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children] at hy
    refine ⟨.expr, c, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk]; exact refs_walkList hy h)
  | staticBlock ks sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children] at hy
    refine ⟨.expr, c.enter ⟨sp, .staticBlock⟩ false, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk]; exact refs_walkList hy h)
  | block ks sp =>
    have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
    simp only [Unified.children] at hy
    refine ⟨.expr, c.push ⟨sp, .block⟩, modeOk_expr _, fun x h => ?_⟩
    cases m <;> first
      | exact absurd rfl (hd _ _)
      | (simp only [walk]; exact refs_walkList hy h)

/-- **The analysis records the name of every rune call** (sec-identifier-resolution): for a call in the
    tree `e` whose callee names a rune, a reference with its base name and span. -/
theorem walk_records (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx), ModeOk m e → Shaped [e] →
    ∀ {f : Es} {args : List Es} {o : Bool} {sp : Span} {q : List PathStep},
      At [e] (.call f args o sp) q → ∀ {r : Rune} {n : String} {s : Span}, Callee f r n s →
      ∃ x ∈ refs (walk m c e), x.name = n ∧ x.sp = s := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c hm hs f args o sp q hat r n s hc
    have sub : ∀ {y}, y ∈ Unified.children e → Shaped [y] := by
      intro y hy x p hx
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
      exact hs x _ (at_down hi hx)
    rcases at_top hat with ⟨rfl, -⟩ | ⟨i, y, q', hy, hat', -⟩
    · have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
      have : ∃ x ∈ refs (walk .expr c f), x.name = n ∧ x.sp = s := by
        cases hc <;> exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
      obtain ⟨x, hx, h⟩ := this
      refine ⟨x, ?_, h⟩
      cases m <;> first
        | exact absurd rfl (hd _ _)
        | (simp only [walk, refs_append, List.mem_append]; exact .inl hx)
    · have hym := List.mem_of_getElem? hy
      have hsz := sizeOf_lt_of_mem_children hym
      by_cases hv : ∃ k ds sp, e = .varDecl k ds sp
      · obtain ⟨k, ds, vsp, rfl⟩ := hv
        have hd : ∀ f i, m ≠ .decl f i := fun f i h => by simpa [isBindingPat] using hm ⟨_, _, h⟩
        have hw : refs (walk m c (.varDecl k ds vsp)) = refs (walkDecls k c ds) := by
          cases m <;> first
            | exact absurd rfl (hd _ _)
            | rfl
        rw [hw]
        rcases refs_walkDecls (k := k) (c := c) hym with h | ⟨t, i', dsp, rfl, h⟩
        · obtain ⟨x, hx, h'⟩ := ih y hsz .expr c (modeOk_expr _) (sub hym) hat' hc
          exact ⟨x, h x hx, h'⟩
        · rcases at_top hat' with ⟨h1, -⟩ | ⟨j, z, q'', hz, hat'', -⟩
          · cases h1
          · have hzm := List.mem_of_getElem? hz
            have hsz' := sizeOf_lt_of_mem_children hzm
            have hsub : Shaped [z] := fun x p hx => sub hym x _ (at_down hz hx)
            have ht : isBindingPat t = true :=
              sub hym (.declarator t i' dsp) [] (.root (List.mem_singleton_self _))
            rcases List.mem_cons.mp hzm with rfl | hzi
            · obtain ⟨x, hx, h'⟩ := ih z (Nat.lt_trans hsz' hsz) (.decl (Es.varForm k) i') c
                (modeOk_of ht) hsub hat'' hc
              exact ⟨x, h x (.inl hx), h'⟩
            · obtain ⟨x, hx, h'⟩ := ih z (Nat.lt_trans hsz' hsz) .expr c (modeOk_expr _) hsub hat'' hc
              exact ⟨x, h x (.inr (refs_walkList hzi hx)), h'⟩
      · have hn := hs e [] (.root (List.mem_singleton_self _))
        by_cases hx : ∃ ls sp, e = .exportNamed ls sp
        · exfalso
          obtain ⟨ls, lsp, rfl⟩ := hx
          have hid := List.all_eq_true.mp hn y hym
          cases y <;> simp [isIdent] at hid
          rcases at_top hat' with ⟨h1, -⟩ | ⟨j, z, _, hz, _⟩
          · cases h1
          · simp [Unified.children] at hz
        · obtain ⟨m', c', hm', h⟩ := contains_child (m := m) (c := c) hm hn
            (fun k ds sp h => hv ⟨k, ds, sp, h⟩) (fun ls sp h => hx ⟨ls, sp, h⟩) hym
          obtain ⟨x, hx, h'⟩ := ih y hsz m' c' hm' (sub hym) hat' hc
          exact ⟨x, h x hx, h'⟩

/-- `walk_records` for the statements of a script or a module, or the root of a template expression. -/
theorem analyze_records {roots : List Es} (hs : Shaped roots) {f : Es} {args : List Es} {o : Bool}
    {sp : Span} {q : List PathStep} (hat : At roots (.call f args o sp) q) {r : Rune} {n : String}
    {s : Span} (hc : Callee f r n s) : ∃ x ∈ refs (analyze roots), x.name = n ∧ x.sp = s := by
  obtain ⟨t, ht, hat⟩ := at_single hat
  obtain ⟨x, hx, h⟩ := walk_records t .expr Es.Ctx.root (modeOk_expr _)
    (fun y p hy => hs y p (at_mono (fun z hz => by rw [List.mem_singleton.mp hz]; exact ht) hy)) hat hc
  exact ⟨x, refs_walkList ht hx, h⟩

/-! ## The rune calls of a Svelte module -/

/-- **Which calls of a Svelte module are rune calls** (sec-rune-references, source.module.runes), on the
    trees alone: a call whose callee names a rune is one exactly when no scope that its path crosses
    (`chainOf`), nor the scope of the module, declares the base name. -/
theorem moduleRuneCall_iff {m : ModuleInput} {side : SideTable} (hwf : TreesWF [⟨m.roots, m.span⟩])
    (hs : Shaped m.roots) {f : Es} {args : List Es} {o : Bool} {sp : Span} {path : List PathStep}
    (hat : At m.roots (.call f args o sp) path) {r : Rune} {n : String} {s : Span}
    (hc : Callee f r n s) :
    RuneCall (moduleEnv m.roots side) (moduleGroup m) r s args path ↔
      resolveIn (Es.decls (analyze m.roots)) (chainOf path ++ [outerScope]) n = none := by
  have hwf' : TreesWF (toGroups [moduleGroup m]) := hwf
  -- a reference at `s` has the scope chain of the call
  have chain : ∀ x ∈ refs (analyze m.roots), x.sp = s → x.ctx.chain = chainOf path ++ [outerScope] :=
    fun x hx hxs => (runeCall_scope (env := ⟨false, [], fun _ _ => true⟩) hwf'
      (List.mem_singleton_self _) (g := moduleGroup m) ⟨_, _, _, hat, _, hc, rfl⟩ hx hxs).1
  have rune_iff : (moduleEnv m.roots side).rune n s = true ↔
      ∃ x ∈ refs (analyze m.roots), x.name = n ∧ x.sp = s ∧
        x.resolved (Es.decls (analyze m.roots)) = none := by
    simp [moduleEnv, List.any_eq_true, and_assoc]
  constructor
  · rintro ⟨f', o', sp', hat', n', hc', hr⟩
    have hn : n' = n := by
      obtain ⟨q, -, hi⟩ := callee_ident hat hc
      obtain ⟨q', -, hi'⟩ := callee_ident hat' hc'
      obtain ⟨t, ht, hit⟩ := at_single hi
      obtain ⟨t', ht', hit'⟩ := at_single hi'
      have hnd : (nameSpansL m.roots).Nodup := by
        have := hwf.1; simpa using this
      rw [nameSpansL_eq] at hnd
      have htt := flatMap_same hnd ht ht' (at_name hit) (at_name hit')
      subst htt
      exact (at_ident_unique t (flatMap_part hnd ht) hit hit').1.symm
    subst hn
    obtain ⟨x, hx, hxn, hxs, hres⟩ := rune_iff.mp hr
    rw [Ref.resolved, chain x hx hxs, hxn] at hres
    exact hres
  · intro h
    obtain ⟨x, hx, hxn, hxs⟩ := analyze_records hs hat hc
    exact ⟨_, _, _, hat, _, hc, rune_iff.mpr ⟨x, hx, hxn, hxs, by
      rw [Ref.resolved, chain x hx hxs, hxn]; exact h⟩⟩

/-- **props.early.placement and props.id.early.placement, for a Svelte module, on the trees alone**:
    every call `$props()` or `$props.id()` without a spread argument whose name is not declared is
    reported, wherever it is. -/
theorem module_call_rejected {m : ModuleInput} {side : SideTable} {co : OptValue}
    {filtered : List String} {ws : List AnyCode} (hv : validateModule co = .ok ws)
    (hwf : TreesWF [⟨m.roots, m.span⟩]) (hs : Shaped m.roots) {f : Es} {args : List Es} {o : Bool}
    {sp : Span} {path : List PathStep} (hat : At m.roots (.call f args o sp) path) {r : Rune}
    {n : String} {s : Span} (hc : Callee f r n s) (hsp : args.any isSpreadArg = false)
    (hn : resolveIn (Es.decls (analyze m.roots)) (chainOf path ++ [outerScope]) n = none) :
    (r = .props → UDiag.ofBase (diag .props_invalid_placement s) ∈
        checkModulePlaced m side co filtered) ∧
      (r = .propsId → UDiag.ofBase (diag .props_id_invalid_placement s) ∈
        checkModulePlaced m side co filtered) ∧
      (r = .host → args = [] → UDiag.ofBase (diag .host_invalid_placement s) ∈
        checkModulePlaced m side co filtered) := by
  have h := (moduleRuneCall_iff (side := side) hwf hs hat hc).mpr hn
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact (props_placement_module m side co filtered hv s).mpr ⟨_, _, h, hsp⟩
  · rintro rfl; exact (propsId_placement_module m side co filtered hv s).mpr ⟨_, _, h, hsp⟩
  · rintro rfl rfl; exact (host_placement_module m side co filtered hv s).mpr ⟨_, h⟩

/-! ## The rune calls of a component -/

/-- **A free reference of the module script with a rune name is a rune reference**: as
    `compEnv_rune_of_analysis`, for a fragment of the module script, whose scope chain also has the
    module-visible snippets (snippet.export.module-visible). -/
theorem compEnv_rune_moduleScript (u : UInput) (c : Component) (hm : (u.ctx c).mode = .runes)
    {f : FragOcc} (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c)
    (hp : f.place = .moduleScript) {e : FragmentEntry} {g : Group} {A : List Item}
    (he : u.syntax.fragment? f.js = some e)
    (hg : groupFor (analysed (toGroups u.groups)) e.span = some (g, A)) {x : Ref} (hx : x ∈ refs A)
    (hin : within f.js.span x.sp = true) (hfree : isFreeIn (Es.decls A) f.js.span x = true)
    (hb : Rune.baseNames.contains x.name = true)
    (hres : resolve (f.env ++ [moduleSnippetFrame (u.ctx c).syn (u.ctx c).st c]) x.name = none)
    (hst : isStoreSubscription (u.ctx c).syn (u.ctx c).st (u.ctx c).opts c x.name = false) :
    (compEnv u c).rune x.name x.sp = true := by
  rw [compEnv_rune_iff]
  refine ⟨hm, ⟨jsRefOf f.js.span x,
    { f with env := f.env ++ [moduleSnippetFrame (u.ctx c).syn (u.ctx c).st c] }⟩, ?_, rfl, rfl, hb,
    hres, .inl ?_⟩
  · show _ ∈ refOccs _ _ _
    unfold refOccs
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, ?_⟩)
    have hp' : (f.place == .moduleScript) = true := by rw [hp]; rfl
    simp only [hp', ↓reduceIte]
    refine List.mem_map.mpr ⟨jsRefOf f.js.span x, ?_, rfl⟩
    have := derived_references (t := u.syntax) he hg
    refine this ▸ ?_
    unfold fragReferences
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hin, hfree]⟩, rfl⟩
  · unfold RefOcc.isStoreSub
    rw [Bool.and_eq_false_iff]
    exact .inr hst

/-- **Which calls of a component are rune calls** (sec-rune-references), on the trees: in runes mode, a
    call in the group `g` whose callee names a rune is a rune call when a fragment `f` of the
    component contains its name, no declaration of the fragment is visible there, the base name
    resolves to nothing in the scope chain of the fragment (for the module script, with the
    module-visible snippets), and it is not a store subscription. That the analysis records the name is
    `analyze_records`, not a hypothesis. -/
theorem componentRuneCall {u : UInput} {c : Component} (hm : (u.ctx c).mode = .runes)
    {g : PlacedGroup} (hs : Shaped g.roots) {fe : Es} {args : List Es} {o : Bool} {sp : Span}
    {path : List PathStep} (hat : At g.roots (.call fe args o sp) path) {r : Rune} {n : String}
    {s : Span} (hc : Callee fe r n s) {f : FragOcc}
    (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c) {e : FragmentEntry} {gsp : Span}
    (he : u.syntax.fragment? f.js = some e)
    (hg : groupFor (analysed (toGroups u.groups)) e.span = some (⟨g.roots, gsp⟩, analyze g.roots))
    (hin : within f.js.span s = true)
    (hfree : ∀ x ∈ refs (analyze g.roots), x.name = n → x.sp = s →
      isFreeIn (Es.decls (analyze g.roots)) f.js.span x = true)
    (hres : resolve (if f.place = .moduleScript then
      f.env ++ [moduleSnippetFrame (u.ctx c).syn (u.ctx c).st c] else f.env) n = none)
    (hst : isStoreSubscription (u.ctx c).syn (u.ctx c).st (u.ctx c).opts c n = false) :
    RuneCall (compEnv u c) g r s args path := by
  obtain ⟨x, hx, rfl, rfl⟩ := analyze_records hs hat hc
  have hb : Rune.baseNames.contains x.name = true := by
    generalize x.name = n at hc
    cases hc <;> decide
  refine ⟨_, _, _, hat, _, hc, ?_⟩
  by_cases hp : f.place = .moduleScript
  · rw [ite_eq_left hp] at hres
    exact compEnv_rune_moduleScript u c hm hf hp he hg hx hin (hfree x hx rfl rfl) hb hres hst
  · rw [ite_eq_right hp] at hres
    exact compEnv_rune_of_analysis u c hm hf hp he hg hx hin (hfree x hx rfl rfl) hb hres hst

/-! ## `$inspect.trace()` in the body of a function -/

/-- **The statements of a function body** (inspect.trace.early.placement: "the first statement of the
    body"; "a directive prologue counts as statements"; every kind of function, method or arrow function
    with a block body, in a component): an `$inspect.trace()` call that is the expression statement with
    the index `i` of the body is reported with `inspect_trace_invalid_placement` exactly when `i` is not
    0, whatever the statements before it are, and with `inspect_trace_generator` exactly when it is
    first and the function is a generator function. -/
theorem trace_statement {u : UInput} {c : Component} (hwf : TreesWF (toGroups u.groups))
    {g : PlacedGroup} (hg : g ∈ u.groups) {k : FnKind} {nm : List Ident} {ps body : List Es}
    {fsp esp csp msp s : Span} {args : List Es} {o : Bool} {i : Nat} {path : List PathStep}
    (hat : At g.roots (.func k nm ps body false fsp) path)
    (hb : body[i]? = some (.node "ExpressionStatement"
      [.call (.member (.ident "$inspect" s) [] (.name "trace") msp) args o csp] esp))
    (hr : (compEnv u c).rune "$inspect" s = true) (hs : args.any isSpreadArg = false) :
    (UDiag.ofBase (diag .inspect_trace_invalid_placement s) ∈ checkPlaced u c ↔ i ≠ 0) ∧
      (UDiag.ofBase (diag .inspect_trace_generator s) ∈ checkPlaced u c ↔
        i = 0 ∧ fsp ∈ u.side.generators) := by
  have h1 : At g.roots _ (⟨.func k nm ps body false fsp, ps.length + i⟩ :: path) :=
    .kid hat (by
      show (ps ++ body)[ps.length + i]? = _
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hb)
  have h2 := At.kid (i := 0) h1 (rfl : (Unified.children (.node "ExpressionStatement"
    [.call (.member (.ident "$inspect" s) [] (.name "trace") msp) args o csp] esp))[0]? = some _)
  have hc : RuneCall (compEnv u c) g .inspectTrace s args _ := ⟨_, _, _, h2, _, .inspectTrace s msp, hr⟩
  have key : ∀ fsp', TracePosition (⟨.node "ExpressionStatement"
      [.call (.member (.ident "$inspect" s) [] (.name "trace") msp) args o csp] esp, 0⟩ ::
        ⟨.func k nm ps body false fsp, ps.length + i⟩ :: path) fsp' ↔ i = 0 ∧ fsp' = fsp := by
    intro fsp'
    constructor
    · rintro ⟨ks, esp', j, k', nm', ps', body', rest, h⟩
      simp only [List.cons.injEq, PathStep.mk.injEq, Es.func.injEq] at h
      obtain ⟨-, ⟨⟨-, -, rfl, -, -, rfl⟩, h⟩, -⟩ := h
      exact ⟨by omega, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  constructor
  · rw [trace_call hwf hg hc hs]
    simp only [key]
    constructor
    · intro h h0; exact h ⟨_, h0, rfl⟩
    · rintro h ⟨_, h0, -⟩; exact h h0
  · by_cases h0 : i = 0
    · rw [(trace_call_generator hwf hg hc hs ((key fsp).mpr ⟨h0, rfl⟩)).1]
      exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩
    · constructor
      · rw [trace_generator]
        rintro ⟨g', hg', args', path', hc', -, fsp', hf', -⟩
        obtain ⟨rfl, -, -, rfl⟩ := runeCall_unique hwf hg hg' hc hc'
        exact absurd ((key fsp').mp hf').1 h0
      · exact fun h => absurd h.1 h0

end SvelteStatic.Pkg06Props01
