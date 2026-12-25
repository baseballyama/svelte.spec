/-
  Annex D.5 (SvelteStatic), package 04-state-01: the early errors of rune references and rune
  calls of a Svelte module, stated on its ECMAScript syntax tree (sec-runes-early-errors,
  sec-rune-references, sec-getrunename).

  `RunePath e n s name` says that the expression `e` is the identifier `n` at `s` followed by
  non-computed member accesses, and that its rune keypath `name` and those of its parts are rune
  names; `getRuneNameEs` is GetRuneName (sec-getrunename) on the tree. The theorems
  `computedProperty_iff`, `renamed_iff`, `removedStateIs_iff`, `invalidName_iff`,
  `missingParentheses_iff`, `spread_iff`, `noArguments_iff` and `argumentsLength_iff` say, for every
  module and every place in it, that `moduleRuneDiags` (which `svelte-model check-module-runes`
  runs) reports a code at an identifier if and only if the module contains an expression to which
  the rule applies. "Contains" is `SOcc`: the node is read as an expression, a statement or an
  assignment target, not as a binding pattern. The syntax tree stays a parameter.
-/
import SvelteStatic.Pkg04State01

namespace SvelteStatic.Pkg04State01

open SvelteCore SvelteStatic.Es

/-! ## Expressions built from a rune reference -/

/-- The name of a non-computed member access (sec-rune-references); a private name is spelled with
    its `#`, so that it is never part of a rune name. -/
def memberName : Key → Option String
  | .name p | .privateName p => some p
  | _ => none

theorem memberStep_some {k : Key} {p : String} : memberName k = some p ↔ memberStep k = .member p := by
  cases k <;> simp [memberName, memberStep]

theorem memberStep_none {k : Key} : memberName k = none ↔ memberStep k = .computed := by
  cases k <;> simp [memberName, memberStep]

/-- `RunePath e n s name`: `e` is the identifier `n` at `s` with non-computed member accesses, and
    its rune keypath is `name` (sec-rune-references: "the rune reference's name followed by `.name`
    for each non-computed `MemberExpression` whose object is the previous part of the chain");
    after each member access the keypath is a rune name, which is when the loop of
    sec-runes-early-errors goes on. -/
inductive RunePath : Es → String → Span → String → Prop
  | ident (n : String) (s : Span) : RunePath (.ident n s) n s n
  | member {o : Es} {n name p : String} {s msp : Span} {pr : List Es} {k : Key} :
      RunePath o n s name → memberName k = some p → IsRuneName (name ++ "." ++ p) →
      RunePath (.member o pr k msp) n s (name ++ "." ++ p)

/-- The name `n` in the context `c` is a rune reference of the module (sec-rune-references): a base
    rune name that resolves to no binding of the scopes that enclose it. A Svelte module has no store
    subscriptions. -/
def FreeRune (roots : List Es) (c : Es.Ctx) (n : String) : Prop :=
  Rune.baseNames.contains n = true ∧ resolveIn (decls (analyze roots)) c.chain n = none

/-- Steps 2 to 5 of GetRuneName (sec-getrunename) on a callee: the identifier at the root of the
    chain, its span, and the keypath after it (`"()"` for the call of step 4). -/
def rootOf : Es → Option (String × Span × String)
  | .ident n s => some (n, s, "")
  | .member o _ k _ =>
    match memberName k, rootOf o with
    | some p, some (n, s, kp) => some (n, s, kp ++ "." ++ p)
    | _, _ => none
  | .call (.ident n s) _ _ _ => some (n, s, "()")
  | _ => none

/-- **GetRuneName(call, scope)** (sec-getrunename) on the syntax tree, with `resolves` for step 6:
    the rune, with the name and the span of the identifier at the root of the callee. It does not
    read whether the call or a member access is optional. -/
def getRuneNameEs (resolves : String → Bool) : Es → Option (Rune × String × Span)
  | .call f _ _ _ =>
    match rootOf f with
    | some (n, s, kp) =>
      if resolves n then none else (Rune.ofName? (n ++ kp)).map (fun r => (r, n, s))
    | none => none
  | _ => none

/-- Whether a name resolves to a binding of the module from the context `c` (sec-resolvebinding). -/
def resolvesIn (roots : List Es) (c : Es.Ctx) (n : String) : Bool :=
  (resolveIn (decls (analyze roots)) c.chain n).isSome

/-! ## Rune names have at most one member access -/

theorem ofName_some {s : String} {r : Rune} : Rune.ofName? s = some r ↔ s = r.name := by
  constructor
  · intro h
    have := List.find?_some h
    simpa using (beq_iff_eq.mp this).symm
  · rintro rfl; exact Rune.ofName?_name r

theorem name_dots (r : Rune) : r.name.toList.count '.' ≤ 1 := by cases r <;> decide

theorem two_dots {a b c : String} : Rune.ofName? (a ++ "." ++ b ++ "." ++ c) = none := by
  cases h : Rune.ofName? (a ++ "." ++ b ++ "." ++ c) with
  | none => rfl
  | some r =>
    have h1 := name_dots r
    rw [← ofName_some.mp h] at h1
    simp [String.toList_append, List.count_append] at h1
    omega

theorem one_dot {a b : String} : a ++ "." ++ b ≠ "$inspect" := by
  intro h
  have h1 := congrArg (fun s => s.toList.count '.') h
  simp [String.toList_append, List.count_append] at h1

theorem inspect_with {n p : String} {r : Rune} (hb : Rune.baseNames.contains n = true)
    (h : Rune.ofName? (n ++ ("()" ++ "." ++ p)) = some r) :
    n = "$inspect" ∧ p = "with" ∧ r = .inspectWith := by
  have h1 := congrArg String.toList (ofName_some.mp h)
  simp only [Rune.baseNames, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases r <;>
    simp [Rune.name, String.toList_append] at h1
  refine ⟨rfl, ?_, rfl⟩
  apply String.toList_injective
  simp [h1]

theorem base_isRuneName {n : String} (hb : Rune.baseNames.contains n = true) : IsRuneName n := by
  simp only [Rune.baseNames, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem RunePath.rootOf {e : Es} {n name : String} {s : Span} (h : RunePath e n s name) :
    ∃ kp, Pkg04State01.rootOf e = some (n, s, kp) ∧ n ++ kp = name := by
  induction h with
  | ident n s => exact ⟨"", rfl, by simp⟩
  | @member _ _ _ p _ _ _ _ _ hk _ ih =>
    obtain ⟨kp, h1, h2⟩ := ih
    refine ⟨kp ++ "." ++ p, ?_, ?_⟩
    · simp only [Pkg04State01.rootOf, hk, h1]
    · rw [← h2]; simp only [String.append_assoc]

/-- GetRuneName on a call, by the form of its callee: a rune keypath that is a rune name, or
    `$inspect(...).with`. -/
theorem rune_callee {f : Es} {n kp : String} {s : Span} {r : Rune}
    (hb : Rune.baseNames.contains n = true) (h : Pkg04State01.rootOf f = some (n, s, kp))
    (hr : Rune.ofName? (n ++ kp) = some r) :
    (RunePath f n s (n ++ kp)) ∨
      (n = "$inspect" ∧ r = .inspectWith ∧ ∃ args o csp pr k msp,
        f = .member (.call (.ident n s) args o csp) pr k msp ∧ memberName k = some "with") := by
  cases f <;> try (simp [Pkg04State01.rootOf] at h; done)
  case ident n' s' =>
    simp only [Pkg04State01.rootOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    left; simpa using RunePath.ident n' s'
  case call f args o csp =>
    cases f <;> try (simp [Pkg04State01.rootOf] at h; done)
    simp only [Pkg04State01.rootOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exfalso
    simp only [Rune.baseNames, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hr <;> cases r <;> decide
  case member o pr k msp =>
    simp only [Pkg04State01.rootOf] at h
    split at h
    · rename_i p n' s' kp' hk ho
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      cases o <;> try (simp [Pkg04State01.rootOf] at ho; done)
      case ident =>
        simp only [Pkg04State01.rootOf, Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl, rfl⟩ := ho
        left
        have h1 : ∀ m : String, m ++ ("" ++ "." ++ p) = m ++ "." ++ p := by
          intro m; simp [String.append_assoc]
        rw [h1] at hr ⊢
        exact .member (.ident _ _) hk (by rw [IsRuneName, hr]; rfl)
      case call f args o csp =>
        cases f <;> try (simp [Pkg04State01.rootOf] at ho; done)
        simp only [Pkg04State01.rootOf, Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl, rfl⟩ := ho
        obtain ⟨h1, h2, h3⟩ := inspect_with hb hr
        subst h2
        exact Or.inr ⟨h1, h3, _, _, _, _, _, _, rfl, hk⟩
      case member o' pr' k' msp' =>
        exfalso
        simp only [Pkg04State01.rootOf] at ho
        split at ho
        · simp only [Option.some.injEq, Prod.mk.injEq] at ho
          obtain ⟨rfl, rfl, rfl⟩ := ho
          rename_i q _ _ kp'' _ _
          have h1 : ∀ m : String, m ++ (kp'' ++ "." ++ q ++ "." ++ p) = (m ++ kp'') ++ "." ++ q ++ "." ++ p := by
            intro m; simp only [String.append_assoc]
          rw [h1, two_dots] at hr; cases hr
        · cases ho
    · cases h

/-! ## The sites of the module are its positions -/

theorem listPos_st {m : SMode} {par : SParent} {c : Es.Ctx} {es : List Es} {q : Pos}
    (h : q ∈ listPos m par c es) : q.st = [] := by
  obtain ⟨y, _, rfl⟩ := mem_listPos_iff.mp h; rfl

theorem listPos_size {m : SMode} {par : SParent} {c : Es.Ctx} {es : List Es} {q : Pos}
    (h : q ∈ listPos m par c es) : sizeOf q.e < sizeOf es := by
  obtain ⟨y, hy, rfl⟩ := mem_listPos_iff.mp h; exact List.sizeOf_lt_of_mem hy

theorem stmtPos_st {ctor first : Bool} {c : Es.Ctx} {es : List Es} {q : Pos}
    (h : q ∈ stmtPos ctor first c es) : q.st = [] := by
  obtain ⟨y, f, _, rfl, _⟩ := mem_stmtPos_iff es first h; rfl

theorem stmtPos_size {ctor first : Bool} {c : Es.Ctx} {es : List Es} {q : Pos}
    (h : q ∈ stmtPos ctor first c es) : sizeOf q.e < sizeOf es := by
  obtain ⟨y, f, hy, rfl, _⟩ := mem_stmtPos_iff es first h; exact List.sizeOf_lt_of_mem hy

theorem declPos_st {k : VarKind} {top : Bool} {c : Es.Ctx} {ds : List Es} {q : Pos}
    (h : q ∈ declPos k top c ds) : q.st = [] := by
  rcases mem_declPos_iff ds h with ⟨t, i, dsp, _, rfl | ⟨y, _, rfl⟩⟩ | ⟨y, _, rfl⟩ <;> rfl

theorem declPos_size {k : VarKind} {top : Bool} {c : Es.Ctx} {ds : List Es} {q : Pos}
    (h : q ∈ declPos k top c ds) : sizeOf q.e < sizeOf ds := by
  rcases mem_declPos_iff ds h with ⟨t, i, dsp, hd, rfl | ⟨y, hy, rfl⟩⟩ | ⟨y, hy, rfl⟩
  · have := List.sizeOf_lt_of_mem hd; simp at this ⊢; omega
  · have := List.sizeOf_lt_of_mem hd
    have := List.sizeOf_lt_of_mem hy; simp at *; omega
  · exact List.sizeOf_lt_of_mem hy

theorem kids_size {p q : Pos} (h : q ∈ p.kids) : sizeOf q.e < sizeOf p.e := by
  obtain ⟨m, st, par, c, e⟩ := p
  cases e <;> cases m <;>
    simp only [Pos.kids, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals try (exact h.elim)
  all_goals
    repeat' first
      | (refine Or.elim h ?_ ?_ <;> clear h <;> intro h)
      | split at h
  all_goals
    first
    | (subst h; simp; omega)
    | (subst h; simp; done)
    | (have := listPos_size h; simp; omega)
    | (have := stmtPos_size h; simp; omega)
    | (have := declPos_size h; simp; omega)

/-- Every site that the walk records below a reached position is the site of an identifier that the
    walk reaches as an expression or an assignment target (the converse of `SOcc.sub`). -/
theorem sw_pos {roots : List Es} : ∀ (N : Nat) (p : Pos), sizeOf p.e < N → SOcc roots p →
    ∀ r ∈ p.sw, ∃ q : Pos, SOcc roots q ∧ q.m ≠ .decl ∧ q.e = .ident r.name r.sp ∧ q.st = r.steps ∧
      q.par = r.parent ∧ q.c = r.ctx
  | 0, _, h, _, _, _ => by omega
  | N + 1, p, h, hp, r, hr => by
    rw [sw_eq] at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨m, st, par, c, e⟩ := p
      cases e <;> cases m <;> simp only [Pos.own, List.mem_singleton, List.not_mem_nil] at hr
      all_goals (subst hr; exact ⟨_, hp, by simp, rfl, rfl, rfl, rfl⟩)
    · obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
      exact sw_pos N q (by have := kids_size hq; omega) (hp.kid hq) r hr

/-- The sites of a module are the identifiers that the walk reaches as expressions or assignment
    targets (sec-identifier-resolution). -/
theorem mem_siteRefs {roots : List Es} {r : SiteRef} :
    r ∈ siteRefs roots ↔ ∃ q : Pos, SOcc roots q ∧ q.m ≠ .decl ∧ q.e = .ident r.name r.sp ∧
      q.st = r.steps ∧ q.par = r.parent ∧ q.c = r.ctx := by
  constructor
  · intro h
    rw [siteRefs_eq] at h
    obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp h
    exact sw_pos _ p (Nat.lt_succ_self _) (.root hp) r hr
  · rintro ⟨⟨m, st, par, c, e⟩, h, hm, he, h1, h2, h3⟩
    simp only at hm he h1 h2 h3
    subst he h1 h2 h3
    exact h.ident hm

theorem rootPos_st {q : Pos} : ∀ {es : List Es}, q ∈ rootPos es → q.st = []
  | [], h => by simp [rootPos] at h
  | e :: es, h => by
    simp only [rootPos, List.mem_append] at h
    rcases h with h | h
    · split at h
      · exact declPos_st h
      · simp only [List.mem_singleton] at h; subst h; rfl
    · exact rootPos_st h

/-- The position from which the walk went on to the object of a member access or to the callee of a
    call (sec-getrunename steps 2 and 3). -/
theorem outer {roots : List Es} {p : Pos} (h : SOcc roots p) {x : RefStep} {st : List RefStep}
    (hst : p.st = x :: st) : p.m ≠ .decl ∧ ∃ q : Pos, SOcc roots q ∧ q.m ≠ .decl ∧ q.st = st ∧
      q.c = p.c ∧ q.par = p.par ∧
      ((∃ pr k sp, q.e = .member p.e pr k sp ∧ x = memberStep k) ∨
        ∃ args o sp, q.e = .call p.e args o sp ∧ x = .callee (args.map isSpreadArg) o false) := by
  cases h with
  | root hp => rw [rootPos_st hp] at hst; cases hst
  | @kid q _ hq hk =>
    obtain ⟨m, st', par, c, e⟩ := q
    cases e <;> cases m <;>
      simp only [Pos.kids, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    all_goals try (exact hk.elim)
    all_goals
      repeat' first
        | (refine Or.elim hk ?_ ?_ <;> clear hk <;> intro hk)
        | split at hk
    all_goals
      first
      | (rw [listPos_st hk] at hst; cases hst; done)
      | (rw [stmtPos_st hk] at hst; cases hst; done)
      | (rw [declPos_st hk] at hst; cases hst; done)
      | (subst hk; cases hst; done)
      | (subst hk; cases hst
         exact ⟨by simp, _, hq, by simp, rfl, rfl, rfl, Or.inl ⟨_, _, _, rfl, rfl⟩⟩)
      | (subst hk; cases hst
         exact ⟨by simp, _, hq, by simp, rfl, rfl, rfl, Or.inr ⟨_, _, _, rfl, rfl⟩⟩)

/-! ## The loop of the early errors, on the tree -/

theorem Keypath.snoc {n name p : String} {st rest : List RefStep}
    (h : Keypath n st name (.member p :: rest)) (hr : IsRuneName (name ++ "." ++ p)) :
    Keypath n st (name ++ "." ++ p) rest := by
  generalize he : RefStep.member p :: rest = st' at h
  induction h with
  | refl => subst he; exact .step hr (.refl _ _)
  | step h1 _ ih => exact .step h1 (ih hr he)

/-- `RuneAt roots q n s name`: the expression at the position `q` of the module is built from the
    rune reference `n` at `s`, and its rune keypath is `name` (`current` and `name` of
    sec-runes-early-errors). -/
def RuneAt (roots : List Es) (q : Pos) (n : String) (s : Span) (name : String) : Prop :=
  SOcc roots q ∧ q.m ≠ .decl ∧ RunePath q.e n s name ∧ FreeRune roots q.c n

/-- From an identifier of the module outward (the loop of sec-runes-early-errors). -/
theorem climb {roots : List Es} {n name0 name : String} {s : Span} {st rest : List RefStep}
    (hk : Keypath name0 st name rest) : ∀ (p : Pos), SOcc roots p → p.m ≠ .decl → p.st = st →
      RunePath p.e n s name0 →
      ∃ q : Pos, SOcc roots q ∧ q.m ≠ .decl ∧ q.st = rest ∧ q.c = p.c ∧ q.par = p.par ∧
        RunePath q.e n s name := by
  induction hk with
  | refl n st => intro p hp hm hst hr; exact ⟨p, hp, hm, hst, rfl, rfl, hr⟩
  | step h1 _ ih =>
    intro p hp hm hst hr
    obtain ⟨_, q, hq, hqm, hqs, hqc, hqp, ⟨pr, k, sp, he, hx⟩ | ⟨_, _, _, _, hx⟩⟩ := outer hp hst
    · obtain ⟨q', h⟩ := ih q hq hqm hqs (by
        rw [he]; exact .member hr (memberStep_some.mpr hx.symm) h1)
      rw [hqc, hqp] at h
      exact ⟨q', h⟩
    · cases hx

/-- From an expression built from an identifier inward to that identifier. -/
theorem descend {roots : List Es} {e : Es} {n name : String} {s : Span} (h : RunePath e n s name) :
    ∀ (q : Pos), SOcc roots q → q.m ≠ .decl → q.e = e →
      ∃ r ∈ siteRefs roots, r.name = n ∧ r.sp = s ∧ r.ctx = q.c ∧ r.parent = q.par ∧
        Keypath n r.steps name q.st := by
  induction h with
  | ident n s =>
    intro q hq hm he
    exact ⟨⟨n, s, q.c, q.st, q.par⟩, mem_siteRefs.mpr ⟨q, hq, hm, he, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      rfl, .refl _ _⟩
  | @member o n name p s msp pr k _ hk hrn ih =>
    intro q hq hm he
    obtain ⟨m, st, par, c, e⟩ := q
    simp only at he hm; subst he
    have h1 := hq.object hm
    obtain ⟨r, hr, e1, e2, e3, e4, hkp⟩ := ih _ h1 (by simp) rfl
    refine ⟨r, hr, e1, e2, e3, e4, ?_⟩
    simp only [memberStep_some.mp hk] at hkp
    exact hkp.snoc hrn

/-- **The loop of sec-runes-early-errors on the steps of a site is the loop on the tree**: the
    expressions that `Keypath` reaches from the rune references of the module at `s` are the
    expressions of the module built from them. -/
theorem runeAt_iff {roots : List Es} {n name : String} {s : Span} {rest : List RefStep} :
    (∃ r ∈ siteRefs roots, isModRuneRef (decls (analyze roots)) r = true ∧ r.name = n ∧ r.sp = s ∧
      Keypath n r.steps name rest) ↔ ∃ q, RuneAt roots q n s name ∧ q.st = rest := by
  constructor
  · rintro ⟨r, hr, hf, rfl, rfl, hk⟩
    obtain ⟨p, hp, hm, he, h1, _, h3⟩ := mem_siteRefs.mp hr
    obtain ⟨q, hq, hqm, hqs, hqc, _, hqr⟩ := climb (n := r.name) (s := r.sp) hk p hp hm h1 (by
      rw [he]; exact .ident _ _)
    simp only [isModRuneRef, Bool.and_eq_true, Option.isNone_iff_eq_none] at hf
    exact ⟨q, ⟨hq, hqm, hqr, hf.1, by rw [hqc, h3]; exact hf.2⟩, hqs⟩
  · rintro ⟨q, ⟨hq, hm, hr, hb, hf⟩, rfl⟩
    obtain ⟨r, hr, e1, e2, e3, _, hk⟩ := descend hr q hq hm rfl
    refine ⟨r, hr, ?_, e1, e2, hk⟩
    simp only [isModRuneRef, Bool.and_eq_true, Option.isNone_iff_eq_none, e1, e3]
    exact ⟨hb, hf⟩

/-- A diagnostic of the runes of a module with a code of sec-runes-early-errors, by the condition of
    the code (`RuneErr`) at the rune references of the module. -/
theorem mem_module_iff {roots : List Es} {k : Code} {s : Span} (hk : runeCode k = true) :
    diag k s ∈ moduleRuneDiags roots ↔
      ∃ r ∈ siteRefs roots, isModRuneRef (decls (analyze roots)) r = true ∧ r.sp = s ∧
        RuneErr k r.name r.steps := by
  have hp : ∀ par r rest, k ∉ modPlace par r rest := by
    intro par r rest
    unfold modPlace
    generalize (if rest.isEmpty = true then par else SParent.other) = q
    intro h
    rw [Option.mem_toList] at h
    unfold modPlacement at h
    cases k <;> simp only [runeCode, Bool.false_eq_true] at hk <;> cases r <;>
      simp only [reduceCtorEq, Option.some.injEq] at h <;>
      (repeat' split at h) <;> simp only [reduceCtorEq, Option.some.injEq] at h
  unfold moduleRuneDiags
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hd⟩
    split at hd
    · rename_i hf
      simp only [modRuneDiags, modKeypath, List.mem_map] at hd
      obtain ⟨c, hc, he⟩ := hd
      simp only [diag, Diagnostic.mk.injEq] at he
      obtain ⟨rfl, hs⟩ := he
      rw [modKeypathCodes_eq, mem_codesG _ _ _ hk (hp _) (by simp)] at hc
      exact ⟨r, hr, hf, hs, hc⟩
    · cases hd
  · rintro ⟨r, hr, hf, rfl, hc⟩
    refine ⟨r, hr, ?_⟩
    rw [ite_eq_left hf]
    simp only [modRuneDiags, modKeypath, List.mem_map]
    refine ⟨k, ?_, rfl⟩
    rw [modKeypathCodes_eq, mem_codesG _ _ _ hk (hp _) (by simp)]
    exact hc

/-! ## The requirements: keypaths -/

/-- `MemberOf roots p n s name k`: at the position `p` the module has a member access with the key
    `k` whose object is built from the rune reference `n` at `s` and has the rune keypath `name`
    (the parent of `current` is a `MemberExpression` whose object is `current`,
    sec-runes-early-errors). -/
def MemberOf (roots : List Es) (p : Pos) (n : String) (s : Span) (name : String) (k : Key) : Prop :=
  SOcc roots p ∧ p.m ≠ .decl ∧ FreeRune roots p.c n ∧
    ∃ o pr sp, p.e = .member o pr k sp ∧ RunePath o n s name

theorem memberOf_iff {roots : List Es} {n name : String} {s : Span} {x : RefStep}
    (hx : ∀ a b c, x ≠ .callee a b c) :
    (∃ q rest, RuneAt roots q n s name ∧ q.st = x :: rest) ↔
      ∃ p k, MemberOf roots p n s name k ∧ memberStep k = x := by
  constructor
  · rintro ⟨q, rest, ⟨hq, hm, hr, hf⟩, hst⟩
    obtain ⟨_, p, hp, hpm, _, hpc, _, ⟨pr, k, sp, he, hx'⟩ | ⟨_, _, _, _, hx'⟩⟩ := outer hq hst
    · exact ⟨p, k, ⟨hp, hpm, by rw [hpc]; exact hf, _, _, _, he, hr⟩, hx'.symm⟩
    · exact absurd hx' (hx _ _ _)
  · rintro ⟨⟨m, st, par, c, e⟩, k, ⟨hp, hm, hf, o, pr, sp, he, hr⟩, rfl⟩
    simp only at he hm; subst he
    exact ⟨_, st, ⟨hp.object hm, by simp, hr, hf⟩, rfl⟩

theorem exists_ref {roots : List Es} {s : Span} {Q : String → List RefStep → Prop} :
    (∃ r ∈ siteRefs roots, isModRuneRef (decls (analyze roots)) r = true ∧ r.sp = s ∧
      ∃ name rest, Keypath r.name r.steps name rest ∧ Q name rest) ↔
    ∃ n name q, RuneAt roots q n s name ∧ Q name q.st := by
  constructor
  · rintro ⟨r, hr, hf, hs, name, rest, hk, hQ⟩
    obtain ⟨q, hq, rfl⟩ := runeAt_iff.mp ⟨r, hr, hf, rfl, hs, hk⟩
    exact ⟨_, _, q, hq, hQ⟩
  · rintro ⟨n, name, q, hq, hQ⟩
    obtain ⟨r, hr, hf, rfl, hs, hk⟩ := runeAt_iff.mpr ⟨q, hq, rfl⟩
    exact ⟨r, hr, hf, hs, name, _, hk, hQ⟩

/-- **state.rune.computed-property**, in every module: `rune_invalid_computed_property` is reported at
    `s` if and only if the module has a computed member access (`$state['raw']`, `$state[x]`) whose
    object is the rune reference at `s` or built from it (`$state.raw[0]`). -/
theorem computedProperty_iff {roots : List Es} {s : Span} :
    diag .rune_invalid_computed_property s ∈ moduleRuneDiags roots ↔
      ∃ p n name k, MemberOf roots p n s name k ∧ memberName k = none := by
  rw [mem_module_iff rfl]
  simp only [RuneErr]
  have h := exists_ref (roots := roots) (s := s) (Q := fun _ st => ∃ rest, st = .computed :: rest)
  constructor
  · rintro ⟨r, hr, hf, hs, name, rest, hk⟩
    obtain ⟨n, name, q, hq, rest, hst⟩ := h.mp ⟨r, hr, hf, hs, name, _, hk, rest, rfl⟩
    obtain ⟨p, k, hp, hk⟩ := (memberOf_iff (by simp)).mp ⟨q, rest, hq, hst⟩
    exact ⟨p, n, name, k, hp, memberStep_none.mpr hk⟩
  · rintro ⟨p, n, name, k, hp, hk⟩
    obtain ⟨q, rest, hq, hst⟩ := (memberOf_iff (x := .computed) (by simp)).mpr ⟨p, k, hp, memberStep_none.mp hk⟩
    obtain ⟨r, hr, hf, hs, name, _, hk, rest, rfl⟩ := h.mpr ⟨n, name, q, hq, rest, hst⟩
    exact ⟨r, hr, hf, hs, name, rest, hk⟩

/-- The member accesses whose keypath has the property `Q`, at the rune references of a module. -/
theorem member_iff {roots : List Es} {s : Span} {Q : String → Prop} :
    (∃ r ∈ siteRefs roots, isModRuneRef (decls (analyze roots)) r = true ∧ r.sp = s ∧
      ∃ name p rest, Keypath r.name r.steps name (.member p :: rest) ∧ Q (name ++ "." ++ p)) ↔
    ∃ p n name k m, MemberOf roots p n s name k ∧ memberName k = some m ∧ Q (name ++ "." ++ m) := by
  have h := exists_ref (roots := roots) (s := s)
    (Q := fun name st => ∃ p rest, st = .member p :: rest ∧ Q (name ++ "." ++ p))
  constructor
  · rintro ⟨r, hr, hf, hs, name, m, rest, hk, hQ⟩
    obtain ⟨n, name, q, hq, m, rest, hst, hQ⟩ := h.mp ⟨r, hr, hf, hs, name, _, hk, m, rest, rfl, hQ⟩
    obtain ⟨p, k, hp, hk⟩ := (memberOf_iff (by simp)).mp ⟨q, rest, hq, hst⟩
    exact ⟨p, n, name, k, m, hp, memberStep_some.mpr hk, hQ⟩
  · rintro ⟨p, n, name, k, m, hp, hk, hQ⟩
    obtain ⟨q, rest, hq, hst⟩ :=
      (memberOf_iff (x := .member m) (by simp)).mpr ⟨p, k, hp, memberStep_some.mp hk⟩
    obtain ⟨r, hr, hf, hs, name, _, hk, m, rest, rfl, hQ⟩ := h.mpr ⟨n, name, q, hq, m, rest, hst, hQ⟩
    exact ⟨r, hr, hf, hs, name, m, rest, hk, hQ⟩

/-- **state.rune.renamed-state-frozen** and **state.rune.renamed-effect-active**, in every module:
    `rune_renamed` is reported at `s` if and only if the module has a non-computed member access
    with the rune keypath `$state.frozen` or `$effect.active` whose rune reference is at `s`. -/
theorem renamed_iff {roots : List Es} {s : Span} :
    diag .rune_renamed s ∈ moduleRuneDiags roots ↔
      ∃ p n name k m, MemberOf roots p n s name k ∧ memberName k = some m ∧
        (name ++ "." ++ m = "$state.frozen" ∨ name ++ "." ++ m = "$effect.active") := by
  rw [mem_module_iff rfl]
  exact member_iff (Q := fun q => q = "$state.frozen" ∨ q = "$effect.active")

/-- **state.rune.removed-state-is**, in every module: `rune_removed` is reported at `s` if and only
    if the module has a member access with the rune keypath `$state.is`. -/
theorem removedStateIs_iff {roots : List Es} {s : Span} :
    diag .rune_removed s ∈ moduleRuneDiags roots ↔
      ∃ p n name k m, MemberOf roots p n s name k ∧ memberName k = some m ∧
        name ++ "." ++ m = "$state.is" := by
  rw [mem_module_iff rfl]
  exact member_iff (Q := fun q => q = "$state.is")

/-- **state.rune.invalid-name**, in every module: `rune_invalid_name` is reported at `s` if and only
    if the module has a non-computed member access of a rune keypath whose own keypath is not a
    rune name and is not one of the three names that have another code. -/
theorem invalidName_iff {roots : List Es} {s : Span} :
    diag .rune_invalid_name s ∈ moduleRuneDiags roots ↔
      ∃ p n name k m, MemberOf roots p n s name k ∧ memberName k = some m ∧
        ¬ IsRuneName (name ++ "." ++ m) ∧ name ++ "." ++ m ≠ "$state.frozen" ∧
        name ++ "." ++ m ≠ "$effect.active" ∧ name ++ "." ++ m ≠ "$state.is" := by
  rw [mem_module_iff rfl]
  exact member_iff (Q := fun q => ¬ IsRuneName q ∧ q ≠ "$state.frozen" ∧ q ≠ "$effect.active" ∧ q ≠ "$state.is")

/-! ## The requirements: missing parentheses -/

/-- `q` is the position of the object of a member access of the module (sec-runes-early-errors: "the
    parent of `current` is a `MemberExpression` whose object is `current`"). -/
def IsObject (roots : List Es) (q : Pos) : Prop :=
  ∃ p pr k sp, SOcc roots p ∧ p.m ≠ .decl ∧ p.e = .member q.e pr k sp ∧
    q = ⟨.expr, memberStep k :: p.st, p.par, p.c, q.e⟩

/-- `q` is the position of the callee of a call of the module (state.rune.missing-parentheses). -/
def IsCallee (roots : List Es) (q : Pos) : Prop :=
  ∃ p args o sp, SOcc roots p ∧ p.m ≠ .decl ∧ p.e = .call q.e args o sp ∧
    q = ⟨.expr, .callee (args.map isSpreadArg) o false :: p.st, p.par, p.c, q.e⟩

/-- A position has no steps exactly when its expression is neither the object of a member access nor
    the callee of a call. -/
theorem st_nil_iff {roots : List Es} {q : Pos} (h : SOcc roots q) :
    q.st = [] ↔ ¬ IsObject roots q ∧ ¬ IsCallee roots q := by
  constructor
  · intro hs
    constructor
    · rintro ⟨p, pr, k, sp, _, _, _, he⟩; rw [he] at hs; cases hs
    · rintro ⟨p, args, o, sp, _, _, _, he⟩; rw [he] at hs; cases hs
  · rintro ⟨h1, h2⟩
    cases hst : q.st with
    | nil => rfl
    | cons x st =>
      exfalso
      obtain ⟨_, p, hp, hpm, hps, hpc, hpp, h'⟩ := outer h hst
      have hm : q.m = .expr := by
        cases h with
        | root hp => rw [rootPos_st hp] at hst; cases hst
        | @kid q' _ hq hk =>
          obtain ⟨m, st', par, c, e⟩ := q'
          cases e <;> cases m <;>
            simp only [Pos.kids, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
          all_goals try (exact hk.elim)
          all_goals
            repeat' first
              | (refine Or.elim hk ?_ ?_ <;> clear hk <;> intro hk)
              | split at hk
          all_goals
            first
            | (rw [listPos_st hk] at hst; cases hst; done)
            | (rw [stmtPos_st hk] at hst; cases hst; done)
            | (rw [declPos_st hk] at hst; cases hst; done)
            | (subst hk; rfl)
            | (subst hk; cases hst; done)
      obtain ⟨m, st0, par, c, e⟩ := q
      simp only at hst hm hpc hpp h' ⊢
      subst hst hm hps hpc hpp
      rcases h' with ⟨pr, k, sp, he, rfl⟩ | ⟨args, o, sp, he, rfl⟩
      · exact h1 ⟨p, pr, k, sp, hp, hpm, he, rfl⟩
      · exact h2 ⟨p, args, o, sp, hp, hpm, he, rfl⟩

/-- **state.rune.missing-parentheses**, in every module: `rune_missing_parentheses` is reported at `s`
    if and only if the module has an expression built from the rune reference at `s`, with a rune
    name as its keypath, that is neither the object of a member access (then the loop goes on) nor
    the callee of a call: an initializer, an operand, the callee of `new`, the tag of a template, an
    assignment target, an argument of a call. -/
theorem missingParentheses_iff {roots : List Es} {s : Span} :
    diag .rune_missing_parentheses s ∈ moduleRuneDiags roots ↔
      ∃ q n name, RuneAt roots q n s name ∧ ¬ IsObject roots q ∧ ¬ IsCallee roots q := by
  rw [mem_module_iff rfl]
  simp only [RuneErr]
  have h := exists_ref (roots := roots) (s := s) (Q := fun _ st => st = [])
  constructor
  · rintro ⟨r, hr, hf, hs, name, hk⟩
    obtain ⟨n, name, q, hq, hst⟩ := h.mp ⟨r, hr, hf, hs, name, _, hk, rfl⟩
    exact ⟨q, n, name, hq, (st_nil_iff hq.1).mp hst⟩
  · rintro ⟨q, n, name, hq, hst⟩
    obtain ⟨r, hr, hf, hs, name, _, hk, rfl⟩ := h.mpr ⟨n, name, q, hq, (st_nil_iff hq.1).mpr hst⟩
    exact ⟨r, hr, hf, hs, name, hk⟩

/-- **state.rune.missing-parentheses-argument**, in every module: when a call of the module, of any
    callee, has an argument that is built from a rune reference and has a rune name as its keypath
    (`console.log($state)`, `fn($state.raw)`), `rune_missing_parentheses` is reported at the
    reference. The reference implementation accepts these arguments (the NOTE of
    sec-runes-early-errors). -/
theorem missingParentheses_argument {roots : List Es} {p : Pos} {f a : Es} {args : List Es}
    {o : Bool} {sp s : Span} {n name : String} (hp : SOcc roots p) (hm : p.m ≠ .decl)
    (he : p.e = .call f args o sp) (ha : a ∈ args) (hr : RunePath a n s name)
    (hf : FreeRune roots p.c n) : diag .rune_missing_parentheses s ∈ moduleRuneDiags roots := by
  obtain ⟨m, st, par, c, e⟩ := p
  simp only at hm he hf; subst he
  have h1 : SOcc roots ⟨.expr, [], .argument,
      if isTrackedRuneCallee f then Es.Ctx.tracked c f else c, a⟩ := by
    apply SOcc.kid hp
    cases m
    · exact List.mem_cons_of_mem _ (mem_listPos ha)
    · exact absurd rfl hm
    · exact List.mem_cons_of_mem _ (mem_listPos ha)
  refine missingParentheses_iff.mpr ⟨_, n, name, ⟨h1, by simp, hr, hf.1, ?_⟩, (st_nil_iff h1).mp rfl⟩
  have : (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c).chain = c.chain := by
    split <;> rfl
  rw [this]; exact hf.2

/-! ## The requirements: the arguments of rune calls -/

/-- `RuneCall roots p r s args`: at the position `p` the module has a rune call of the rune `r`
    (sec-getrunename: "`GetRuneName(call, scope)` is `r`, where `scope` is the scope of `call`") with
    the arguments `args`, and the rune reference is at `s`. The name at the root of the callee is a
    base rune name (which GetRuneName implies for the names of ECMAScript identifiers: they have
    no `.`). -/
def RuneCall (roots : List Es) (p : Pos) (r : Rune) (s : Span) (args : List Es) : Prop :=
  SOcc roots p ∧ p.m ≠ .decl ∧ (∃ f o sp, p.e = .call f args o sp) ∧
    ∃ n, Rune.baseNames.contains n = true ∧
      getRuneNameEs (resolvesIn roots p.c) p.e = some (r, n, s)

theorem getRuneNameEs_call {roots : List Es} {c : Es.Ctx} {f : Es} {args : List Es} {o : Bool} {sp : Span}
    {r : Rune} {n : String} {s : Span} :
    getRuneNameEs (resolvesIn roots c) (.call f args o sp) = some (r, n, s) ↔
      ∃ kp, rootOf f = some (n, s, kp) ∧ resolveIn (decls (analyze roots)) c.chain n = none ∧
        Rune.ofName? (n ++ kp) = some r := by
  unfold getRuneNameEs
  cases hf : rootOf f with
  | none => simp only [hf]; simp
  | some q =>
    obtain ⟨n', s', kp⟩ := q
    simp only [hf]
    rcases Option.eq_none_or_eq_some (resolveIn (decls (analyze roots)) c.chain n') with hr | ⟨d, hr⟩
    · rw [ite_eq_right (by simp [resolvesIn, hr])]
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq]
      constructor
      · rintro ⟨r', h, rfl, rfl, rfl⟩; exact ⟨kp, ⟨rfl, rfl, rfl⟩, hr, h⟩
      · rintro ⟨kp', ⟨rfl, rfl, rfl⟩, _, h⟩; exact ⟨r, h, rfl, rfl, rfl⟩
    · rw [ite_eq_left (by simp [resolvesIn, hr])]
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, false_iff]
      rintro ⟨kp', ⟨rfl, rfl, rfl⟩, h, _⟩
      rw [hr] at h; cases h

/-- **The rune calls that the rules see are the rune calls of GetRuneName** (sec-getrunename): the
    calls that the loop of sec-runes-early-errors reaches from the rune references of a module at
    `s` are the calls of the module whose GetRuneName is a rune, with the identifier at `s`. -/
theorem runeCall_iff {roots : List Es} {r : Rune} {s : Span} {spread : List Bool} :
    (∃ x ∈ siteRefs roots, isModRuneRef (decls (analyze roots)) x = true ∧ x.sp = s ∧
      ∃ rest, RuneCallAt x.name x.steps r spread rest) ↔
    ∃ p args, RuneCall roots p r s args ∧ args.map isSpreadArg = spread := by
  constructor
  · rintro ⟨x, hx, hf, hs, rest, hc⟩
    cases hc with
    | direct hk hr =>
      obtain ⟨q, ⟨hq, hm, hp, hb, hres⟩, hst⟩ := runeAt_iff.mp ⟨x, hx, hf, rfl, hs, hk⟩
      obtain ⟨_, p, hp', hpm, _, hpc, _, ⟨_, k, _, _, h⟩ | ⟨args, o, sp, he, h⟩⟩ := outer hq hst
      · cases k <;> cases h
      · cases h
        obtain ⟨kp, h1, h2⟩ := hp.rootOf
        refine ⟨p, args, ⟨hp', hpm, ⟨_, _, _, he⟩, x.name, hb, ?_⟩, rfl⟩
        rw [he]
        exact getRuneNameEs_call.mpr ⟨kp, h1, by rw [hpc]; exact hres, by rw [h2]; exact hr⟩
    | withCall hk hr =>
      obtain ⟨q, ⟨hq, hm, hp, hb, hres⟩, hst⟩ := runeAt_iff.mp ⟨x, hx, hf, rfl, hs, hk⟩
      obtain ⟨_, p, hp', hpm, hps, hpc, _, ⟨_, k, _, _, h⟩ | ⟨args, o, sp, he, h⟩⟩ := outer hq hst
      · cases k <;> cases h
      cases h
      obtain ⟨_, p2, hp2, hpm2, hps2, hpc2, _, ⟨pr, k, sp2, he2, h⟩ | ⟨_, _, _, _, h⟩⟩ := outer hp' hps
      · obtain ⟨_, p3, hp3, hpm3, _, hpc3, _, ⟨_, k3, _, _, h3⟩ | ⟨args3, o3, sp3, he3, h3⟩⟩ :=
          outer hp2 hps2
        · cases k3 <;> cases h3
        cases h3
        -- the keypath before the call is `$inspect`, so the callee is the identifier itself
        have hin := ofName_some.mp hr
        have hid : q.e = .ident x.name s ∧ x.name = "$inspect" := by
          generalize q.e = e at hp
          cases hp with
          | ident n s0 => exact ⟨rfl, hin⟩
          | member _ _ _ => exact absurd hin one_dot
        refine ⟨p3, args3, ⟨hp3, hpm3, ⟨_, _, _, he3⟩, x.name, hb, ?_⟩, rfl⟩
        rw [he3]
        refine getRuneNameEs_call.mpr ⟨"()" ++ "." ++ "with", ?_, ?_, ?_⟩
        · rw [he2, he, hid.1]
          simp only [rootOf, memberStep_some.mpr h.symm]
        · rw [hpc3, hpc2, hpc]; exact hres
        · rw [hid.2]; decide
      · cases h
  · rintro ⟨⟨m, st, par, c, e⟩, args, ⟨hp, hm, ⟨f, o, sp, he⟩, n, hb, hg⟩, rfl⟩
    simp only at hm he hg; subst he
    obtain ⟨kp, h1, h2, h3⟩ := getRuneNameEs_call.mp hg
    have hq := hp.callee hm
    rcases rune_callee hb h1 h3 with h | ⟨rfl, rfl, args', o', csp, pr, k, msp, rfl, hk⟩
    · obtain ⟨x, hx, hf, hn, hs, hk⟩ := runeAt_iff.mpr ⟨_, ⟨hq, by simp, h, hb, h2⟩, rfl⟩
      subst hn
      exact ⟨x, hx, hf, hs, _, .direct hk h3⟩
    · have hq2 := (hq.object (by simp)).callee (by simp)
      obtain ⟨x, hx, hf, hn, hs, hk'⟩ := runeAt_iff.mpr ⟨_, ⟨hq2, by simp, .ident _ _, hb, h2⟩, rfl⟩
      simp only [memberStep_some.mp hk] at hk'
      rw [← hn] at hk'
      exact ⟨x, hx, hf, hs, _, .withCall hk' (by rw [hn]; decide)⟩

/-- `HiddenBySpread r args`: `r` is one of the runes of chapter 06 whose spread check precedes the
    other checks of a call (props.early.spread-precedence), and `args` has a spread element: then
    only `rune_invalid_spread` is reported. -/
def HiddenBySpread (r : Rune) (args : List Es) : Prop :=
  (r = .props ∨ r = .propsId ∨ r = .bindable ∨ r = .host ∨ r = .inspectTrace) ∧
    ∃ a ∈ args, isSpreadArg a = true

theorem hidden_iff {r : Rune} {args : List Es} :
    Hidden r (args.map isSpreadArg) ↔ HiddenBySpread r args := by
  unfold Hidden HiddenBySpread
  have : (true ∈ args.map isSpreadArg) ↔ ∃ a ∈ args, isSpreadArg a = true := by
    simp [List.mem_map]
  rw [this]
  cases r <;> simp (config := { decide := true })

/-- The codes about the calls, by the rune calls of the module. -/
theorem call_iff {roots : List Es} {s : Span} {Q : Rune → List Bool → Prop} :
    (∃ x ∈ siteRefs roots, isModRuneRef (decls (analyze roots)) x = true ∧ x.sp = s ∧
      ∃ r spread rest, RuneCallAt x.name x.steps r spread rest ∧ Q r spread) ↔
    ∃ p r args, RuneCall roots p r s args ∧ Q r (args.map isSpreadArg) := by
  constructor
  · rintro ⟨x, hx, hf, hs, r, spread, rest, hc, hQ⟩
    obtain ⟨p, args, hp, rfl⟩ := runeCall_iff.mp ⟨x, hx, hf, hs, rest, hc⟩
    exact ⟨p, r, args, hp, hQ⟩
  · rintro ⟨p, r, args, hp, hQ⟩
    obtain ⟨x, hx, hf, hs, rest, hc⟩ := runeCall_iff.mpr ⟨p, args, hp, rfl⟩
    exact ⟨x, hx, hf, hs, r, _, rest, hc, hQ⟩

/-- **state.rune.spread**, in every module: `rune_invalid_spread` is reported at `s` if and only if
    the module has a rune call, of any rune other than `$inspect`, with a spread element among its
    arguments, whose rune reference is at `s`. -/
theorem spread_iff {roots : List Es} {s : Span} :
    diag .rune_invalid_spread s ∈ moduleRuneDiags roots ↔
      ∃ p r args, RuneCall roots p r s args ∧ r ≠ .inspect ∧ ∃ a ∈ args, isSpreadArg a = true := by
  rw [mem_module_iff rfl]
  have h := call_iff (roots := roots) (s := s) (Q := fun r spread => r ≠ .inspect ∧ true ∈ spread)
  simp only [List.mem_map] at h
  exact h

/-- **state.rune.no-arguments**, in every module: `rune_invalid_arguments` is reported at `s` if and
    only if the module has a call of `$props`, `$props.id`, `$host` or `$effect.tracking` with one or
    more arguments (of which none is a spread element, except for `$effect.tracking`:
    props.early.spread-precedence; `noArguments_rejected` states that the call is rejected in any
    case). -/
theorem noArguments_iff {roots : List Es} {s : Span} :
    diag .rune_invalid_arguments s ∈ moduleRuneDiags roots ↔
      ∃ p r args, RuneCall roots p r s args ∧
        (r = .props ∨ r = .propsId ∨ r = .host ∨ r = .effectTracking) ∧ args ≠ [] ∧
        ¬ HiddenBySpread r args := by
  rw [mem_module_iff rfl]
  have h := call_iff (roots := roots) (s := s) (Q := fun r spread =>
    (r = .props ∨ r = .propsId ∨ r = .host ∨ r = .effectTracking) ∧ spread ≠ [] ∧ ¬ Hidden r spread)
  simp only [hidden_iff, ne_eq, List.map_eq_nil_iff] at h
  exact h

/-- The table of the numbers of arguments of sec-runes-early-errors: the rune `r` does not allow `n`
    arguments (the runes of state.rune.no-arguments have a code of their own). -/
def BadCount (r : Rune) (n : Nat) : Prop :=
  ((r = .state ∨ r = .stateRaw ∨ r = .bindable ∨ r = .inspectTrace) ∧ 2 ≤ n) ∨
  ((r = .derived ∨ r = .derivedBy ∨ r = .effect ∨ r = .effectPre ∨ r = .effectRoot ∨
    r = .inspectWith ∨ r = .stateSnapshot ∨ r = .stateEager) ∧ n ≠ 1) ∨
  (r = .inspect ∧ n = 0)

theorem argsAllowed_iff {r : Rune} {n : Nat} : Ctx.argsAllowed r n = false ↔ BadCount r n := by
  cases r <;> simp [Ctx.argsAllowed, BadCount] <;> omega

/-- **The table of the numbers of arguments**, in every module (state.rune.arguments-state,
    state.rune.arguments-snapshot, state.rune.arguments-eager and the other rows):
    `rune_invalid_arguments_length` is reported at `s` if and only if the module has a rune call
    whose number of arguments its rune does not allow (and is not hidden by
    props.early.spread-precedence, which concerns no rune of chapter 04). -/
theorem argumentsLength_iff {roots : List Es} {s : Span} :
    diag .rune_invalid_arguments_length s ∈ moduleRuneDiags roots ↔
      ∃ p r args, RuneCall roots p r s args ∧ BadCount r args.length ∧ ¬ HiddenBySpread r args := by
  rw [mem_module_iff rfl]
  have h := call_iff (roots := roots) (s := s) (Q := fun r spread =>
    Ctx.argsAllowed r spread.length = false ∧ ¬ Hidden r spread)
  simp only [hidden_iff, argsAllowed_iff, List.length_map] at h
  simp only [RuneErr, argsAllowed_iff]
  exact h

/-! ## One rune call -/

/-- A rune call with arguments of a rune that takes none is rejected, with `rune_invalid_arguments`
    or, when an argument is a spread element, `rune_invalid_spread` (state.rune.no-arguments,
    props.early.spread-precedence). -/
theorem noArguments_rejected {roots : List Es} {p : Pos} {r : Rune} {s : Span} {args : List Es}
    (h : RuneCall roots p r s args)
    (hr : r = .props ∨ r = .propsId ∨ r = .host ∨ r = .effectTracking) (ha : args ≠ []) :
    diag .rune_invalid_arguments s ∈ moduleRuneDiags roots ∨
      diag .rune_invalid_spread s ∈ moduleRuneDiags roots := by
  by_cases hs : HiddenBySpread r args
  · exact Or.inr (spread_iff.mpr ⟨p, r, args, h, by rcases hr with rfl | rfl | rfl | rfl <;> simp, hs.2⟩)
  · exact Or.inl (noArguments_iff.mpr ⟨p, r, args, h, hr, ha, hs⟩)

/-- **state.rune.arguments-state**: a call of `$state` or `$state.raw` with two or more arguments,
    anywhere in a module and optional or not, is rejected with `rune_invalid_arguments_length`. -/
theorem argumentsState {roots : List Es} {p : Pos} {r : Rune} {s : Span} {args : List Es}
    (h : RuneCall roots p r s args) (hr : r = .state ∨ r = .stateRaw) (hn : 2 ≤ args.length) :
    diag .rune_invalid_arguments_length s ∈ moduleRuneDiags roots :=
  argumentsLength_iff.mpr ⟨p, r, args, h, Or.inl ⟨by rcases hr with rfl | rfl <;> simp, hn⟩,
    by rcases hr with rfl | rfl <;> simp [HiddenBySpread]⟩

/-- **state.rune.arguments-snapshot** and **state.rune.arguments-eager**: a call of
    `$state.snapshot` or `$state.eager` with zero or with two or more arguments, anywhere in a
    module and optional or not, is rejected with `rune_invalid_arguments_length`. -/
theorem argumentsSnapshotEager {roots : List Es} {p : Pos} {r : Rune} {s : Span} {args : List Es}
    (h : RuneCall roots p r s args) (hr : r = .stateSnapshot ∨ r = .stateEager)
    (hn : args.length ≠ 1) :
    diag .rune_invalid_arguments_length s ∈ moduleRuneDiags roots :=
  argumentsLength_iff.mpr ⟨p, r, args, h, Or.inr (Or.inl ⟨by rcases hr with rfl | rfl <;> simp, hn⟩),
    by rcases hr with rfl | rfl <;> simp [HiddenBySpread]⟩

/-- The converse for one rune: if every rune call of the module whose rune reference is at `s` is a
    call of `$state` or `$state.raw` with at most one argument, or of `$state.snapshot` or
    `$state.eager` with exactly one, then `rune_invalid_arguments_length` is not reported at `s`
    (state.rune.arguments-state, state.rune.arguments-snapshot, state.rune.arguments-eager). -/
theorem arguments_accepted {roots : List Es} {s : Span}
    (h : ∀ p r args, RuneCall roots p r s args →
      ((r = .state ∨ r = .stateRaw) ∧ args.length ≤ 1) ∨
      ((r = .stateSnapshot ∨ r = .stateEager) ∧ args.length = 1)) :
    diag .rune_invalid_arguments_length s ∉ moduleRuneDiags roots := by
  rw [argumentsLength_iff]
  rintro ⟨p, r, args, hc, hb, _⟩
  unfold BadCount at hb
  rcases h p r args hc with ⟨rfl | rfl, hn⟩ | ⟨rfl | rfl, hn⟩ <;> simp at hb <;> omega

/-! ## Shadowed names and optional calls -/

/-- **state.rune.shadowed**, in every module: when every occurrence, as an expression, of an
    identifier at `s` resolves to a binding of the module (a parameter named `$state`, say), no
    diagnostic of the runes is at `s`, whatever its name, its member accesses and its calls: it is
    not treated as a rune reference. -/
theorem shadowed_module {roots : List Es} {s : Span}
    (h : ∀ p n, SOcc roots p → p.m ≠ .decl → p.e = .ident n s → resolvesIn roots p.c n = true) :
    ∀ d ∈ moduleRuneDiags roots, d.span ≠ s := by
  apply module_shadowed
  intro r hr hs
  obtain ⟨q, hq, hm, he, _, _, hc⟩ := mem_siteRefs.mp hr
  rw [← hc]; exact h q r.name hq hm (by rw [he, hs])

/-- **state.rune.shadowed**: GetRuneName of a call whose callee is rooted at an identifier that
    resolves to a binding is null, so the call is not a rune call: every rule about rune calls, and
    the meaning of the call (`Pkg04State01Runtime.lean`), leaves it alone. -/
theorem shadowed_getRuneName {resolves : String → Bool} {f : Es} {args : List Es} {o : Bool}
    {sp : Span} {n kp : String} {s : Span} (hf : rootOf f = some (n, s, kp))
    (h : resolves n = true) : getRuneNameEs resolves (.call f args o sp) = none := by
  simp [getRuneNameEs, hf, h]

/-- The runes that may be called in any expression position: they have no placement rule
    (sec-getrunename; state.snapshot.anywhere, state.eager.anywhere, effect.root). -/
def Anywhere (r : Rune) : Prop :=
  r = .stateSnapshot ∨ r = .stateEager ∨ r = .effectRoot ∨ r = .effectTracking ∨ r = .effectPending

/-- The diagnostics of the sites of an expression built from a rune reference depend on the steps
    and the parent after it only through the codes of its keypath (sec-runes-early-errors). -/
theorem runePath_diags (ds : List Decl) {c : Es.Ctx} {f : Es} {n name : String} {s : Span}
    (hr : RunePath f n s name) : ∀ (st1 st2 : List RefStep) (par1 par2 : SParent),
    modKeypathCodes par1 name st1 = modKeypathCodes par2 name st2 →
    (sw .expr st1 par1 c f).flatMap (fun r => if isModRuneRef ds r then modRuneDiags r else []) =
      (sw .expr st2 par2 c f).flatMap (fun r => if isModRuneRef ds r then modRuneDiags r else []) := by
  induction hr with
  | ident n s =>
    intro st1 st2 par1 par2 h
    simp only [sw, List.flatMap_cons, List.flatMap_nil, List.append_nil, isModRuneRef, modRuneDiags,
      modKeypath, h]
    rfl
  | @member o n name p s msp pr k _ hk hrn ih =>
    intro st1 st2 par1 par2 h
    simp only [sw, List.flatMap_append, memberStep_some.mp hk]
    rw [ih _ _ _ _ (show modKeypathCodes par1 name (.member p :: st1) =
      modKeypathCodes par2 name (.member p :: st2) by
        simp only [modKeypathCodes]
        rw [ite_eq_left (show (Rune.ofName? (name ++ "." ++ p)).isSome = true from hrn),
          ite_eq_left (show (Rune.ofName? (name ++ "." ++ p)).isSome = true from hrn), h])]

/-- **state.rune.optional-call**, the static half, in every module: a call `f(args)` of a rune that
    may appear anywhere has the same diagnostics as the optional call `f?.(args)` wrapped by its
    `ChainExpression`, in every context, for all arguments and all callees that GetRuneName gives
    such a rune (`$state.snapshot`, `$state.eager`, ...). `D` is what `moduleRuneDiags` reports for
    the sites of an expression in the scopes `ds`. -/
theorem optionalCall_static (ds : List Decl) (D : List SiteRef → List Diagnostic)
    (hD : D = fun rs => rs.flatMap (fun r => if isModRuneRef ds r then modRuneDiags r else []))
    {m : SMode} {st : List RefStep} {par : SParent} {c : Es.Ctx} {f : Es} {args : List Es}
    {sp csp : Span} {r : Rune} {n name : String} {s : Span}
    (hr : RunePath f n s name) (hn : Rune.ofName? name = some r) (ha : Anywhere r) :
    D (sw m st par c (.node "ChainExpression" [.call f args true sp] csp)) =
      D (sw m st par c (.call f args false sp)) := by
  subst hD
  have hc : modKeypathCodes .chain name [.callee (args.map isSpreadArg) true false] =
      modKeypathCodes par name (.callee (args.map isSpreadArg) false false :: st) := by
    have hni : ∀ (s2 : List Bool) (o a : Bool) (t rest : List RefStep),
        Rune.ofName? name = some .inspect → rest = .member "with" :: .callee s2 o a :: t → False := by
      intro _ _ _ _ _ h; rw [hn] at h; cases h
      rcases ha with h | h | h | h | h <;> cases h
    have hpl : ∀ q, modPlacement r q = none := by
      intro q; rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [modKeypathCodes]
    rw [modCallCodes_eq _ _ _ false, modCallCodes_eq _ _ _ false,
      callG_some hn (fun s2 o a t => hni s2 o a t _), callG_some hn (fun s2 o a t => hni s2 o a t _)]
    simp only [oneG, modPlace, hpl]
  have he : stmtNodeParent (par.here st) "ChainExpression" = .chain := by
    generalize par.here st = q
    cases q <;> simp [stmtNodeParent, nodeParent]
  cases m <;> simp only [sw, swList, he, List.append_nil, List.flatMap_append, List.flatMap_nil] <;>
    rw [runePath_diags ds hr _ _ _ _ hc]

end SvelteStatic.Pkg04State01
