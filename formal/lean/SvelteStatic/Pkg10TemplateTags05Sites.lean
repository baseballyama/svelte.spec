/-
  Annex D.5 (SvelteStatic), package 10-template-tags-05: how the rune references of an expression
  depend on the place of the expression (const.runes-in-initializer, decl.runes).

  `sw` (ModRunes.lean) walks an expression and records, for every reference, the member accesses and
  calls around it and the parent of the outermost expression so reached. This file proves that the
  parent of the whole expression and the scopes around it are read only where the requirements say:

  * `sw_ctx`: the scopes around the expression change nothing but the scopes of the references;
  * `sw_core`, `sw_parent`: another parent of the expression changes only the parent of the
    reference at the root of the chain of member accesses and calls that is the whole expression
    (`chainFrom`);
  * `chain_call`: if such a reference makes a rune call that is not itself called or accessed, the
    whole expression is that rune call.
-/
import SvelteStatic.Pkg05DerivedEffects01Component
import SvelteStatic.Pkg04State01Tree

namespace SvelteStatic.Pkg10TemplateTags05

open SvelteCore SvelteStatic.Es
open SvelteStatic.Pkg04State01 (Keypath IsRuneName RunePath memberName memberStep_some)

/-! ## The scopes around an expression -/

/-- A site without its scopes: what the rules of the runes read (sec-runes-early-errors). -/
def bare (r : SiteRef) : String × Span × List RefStep × SParent := (r.name, r.sp, r.steps, r.parent)

mutual

/-- The scopes around a node change nothing but the scopes of its references (sec-getrunename). -/
theorem sw_ctx : ∀ (e : Es) (m : SMode) (st : List RefStep) (par : SParent) (c c' : Es.Ctx),
    (sw m st par c e).map bare = (sw m st par c' e).map bare
  | .ident n sp, m, st, par, c, c' => by cases m <;> simp [sw, bare]
  | .leaf _ _, m, st, par, c, c' => by simp [sw]
  | .lit _ _, m, st, par, c, c' => by simp [sw]
  | .node t ks _, m, st, par, c, c' => by
    cases m <;> simp only [sw]
    all_goals exact swList_ctx ks _ _ c c'
  | .call callee args o _, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (sw_ctx callee _ _ _ c c')) (swList_ctx args _ _ _ _)
  | .new callee args _, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (sw_ctx callee _ _ _ c c')) (swList_ctx args _ _ _ _)
  | .member o p k _, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (sw_ctx o _ _ _ c c')) (swList_ctx p _ _ _ _)
  | .assign op t v _, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (sw_ctx t _ _ _ c c')) (sw_ctx v _ _ _ _ _)
  | .update t _, m, st, par, c, c' => by
    cases m <;> simp only [sw]
    all_goals exact sw_ctx t _ _ _ c c'
  | .await a _, m, st, par, c, c' => by
    cases m <;> simp only [sw]
    all_goals exact sw_ctx a _ _ _ c c'
  | .func k name params body eb sp, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals
      refine congr (congrArg _ (swList_ctx params _ _ _ _)) ?_
      split
      · exact swList_ctx body _ _ _ _
      · exact swStmts_ctx body _ _ _ _
  | .cls d name sup members sp, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (swList_ctx sup _ _ _ _)) (swList_ctx members _ _ _ _)
  | .field s _ ke v _, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (swList_ctx ke _ _ _ _)) (swList_ctx v _ _ _ _)
  | .method kind _ _ ke f _, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (swList_ctx ke _ _ _ _)) (sw_ctx f _ _ _ _ _)
  | .staticBlock body sp, m, st, par, c, c' => by
    cases m <;> simp only [sw]
    all_goals exact swStmts_ctx body _ _ _ _
  | .objectPat ps _, m, st, par, c, c' => by simp only [sw]; exact swList_ctx ps _ _ _ _
  | .arrayPat es _, m, st, par, c, c' => by simp only [sw]; exact swList_ctx es _ _ _ _
  | .property ke v _, m, st, par, c, c' => by
    simp only [sw, List.map_append]
    exact congr (congrArg _ (swList_ctx ke _ _ _ _)) (sw_ctx v _ _ _ _ _)
  | .defaultVal t v _, m, st, par, c, c' => by
    simp only [sw, List.map_append]
    exact congr (congrArg _ (sw_ctx t _ _ _ _ _)) (sw_ctx v _ _ _ _ _)
  | .rest a _, m, st, par, c, c' => by simp only [sw]; exact sw_ctx a _ _ _ _ _
  | .varDecl k ds _, m, st, par, c, c' => by
    cases m <;> simp only [sw]
    all_goals exact swDecls_ctx ds _ _ _ _
  | .declarator t i _, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (sw_ctx t _ _ _ _ _)) (swList_ctx i _ _ _ _)
  | .block body sp, m, st, par, c, c' => by
    cases m <;> simp only [sw]
    all_goals exact swList_ctx body _ _ _ _
  | .forStmt head body sp, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (swList_ctx head _ _ _ _)) (sw_ctx body _ _ _ _ _)
  | .forInOf _ l r body sp, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (congr (congrArg _ (sw_ctx l _ _ _ _ _))
      (sw_ctx r _ _ _ _ _))) (sw_ctx body _ _ _ _ _)
  | .catchClause ps body sp, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (swList_ctx ps _ _ _ _)) (swList_ctx body _ _ _ _)
  | .switchStmt d cs sp, m, st, par, c, c' => by
    cases m <;> simp only [sw, List.map_append]
    all_goals exact congr (congrArg _ (sw_ctx d _ _ _ _ _)) (swList_ctx cs _ _ _ _)
  | .labeled dollar body sp, m, st, par, c, c' => by
    cases m <;> simp only [sw]
    all_goals exact sw_ctx body _ _ _ _ _
  | .importDecl .., m, st, par, c, c' => by simp [sw]
  | .exportNamed .., m, st, par, c, c' => by simp [sw]

/-- `sw_ctx` for a list of nodes. (sec-getrunename) -/
theorem swList_ctx : ∀ (es : List Es) (m : SMode) (par : SParent) (c c' : Es.Ctx),
    (swList m par c es).map bare = (swList m par c' es).map bare
  | [], m, par, c, c' => by simp [swList]
  | e :: es, m, par, c, c' => by
    simp only [swList, List.map_append]
    exact congr (congrArg _ (sw_ctx e _ _ _ _ _)) (swList_ctx es _ _ _ _)

/-- `sw_ctx` for the statements of a function body. (sec-getrunename) -/
theorem swStmts_ctx : ∀ (es : List Es) (ctor first : Bool) (c c' : Es.Ctx),
    (swStmts ctor first c es).map bare = (swStmts ctor first c' es).map bare
  | [], _, _, c, c' => by simp [swStmts]
  | e :: es, ctor, first, c, c' => by
    simp only [swStmts, List.map_append]
    exact congr (congrArg _ (sw_ctx e _ _ _ _ _)) (swStmts_ctx es _ _ _ _)

/-- `sw_ctx` for the declarators of a declaration. (sec-getrunename) -/
theorem swDecls_ctx : ∀ (ds : List Es) (k : VarKind) (top : Bool) (c c' : Es.Ctx),
    (swDecls k top c ds).map bare = (swDecls k top c' ds).map bare
  | [], _, _, c, c' => by simp [swDecls]
  | d :: ds, k, top, c, c' => by
    have h := swDecls_ctx ds k top c c'
    cases d with
    | declarator t i s =>
      simp only [swDecls, List.map_append]
      exact congr (congrArg _ (congr (congrArg _ (sw_ctx t _ _ _ _ _)) (swList_ctx i _ _ _ _))) h
    | _ =>
      simp only [swDecls, List.map_append]
      exact congr (congrArg _ (sw_ctx _ _ _ _ _ _)) h

end

/-! ## The parent of an expression -/

/-- The reference at the root of the chain of member accesses and calls that is the expression `x`,
    with the steps from it (`st` are those outside `x`), if `x` is such a chain
    (sec-getrunename). -/
def chainFrom (st : List RefStep) : Es → Option (String × Span × List RefStep)
  | .ident n sp => some (n, sp, st)
  | .call f args o _ => chainFrom (.callee (args.map isSpreadArg) o false :: st) f
  | .member o _ k _ => chainFrom (memberStep k :: st) o
  | _ => none

/-- A parent that no node but the reference at the root of the chain reads: it is not the place of a
    statement, of the function of a constructor or of an expression statement of a constructor
    (sec-isvalidstateruneplacement). -/
def Quiet (par : SParent) : Prop :=
  (∀ t, stmtNodeParent par t = nodeParent t) ∧ par.ctorStmt = false ∧ par.isCtorFn = false

theorem quiet_other : Quiet .other := ⟨fun _ => rfl, rfl, rfl⟩
theorem quiet_init (k : VarKind) (t : DeclTarget) (top : Bool) : Quiet (.declInit k t top) :=
  ⟨fun _ => rfl, rfl, rfl⟩

theorem Quiet.here {par : SParent} (h : Quiet par) (st : List RefStep) : Quiet (par.here st) := by
  unfold SParent.here
  split
  · exact h
  · exact quiet_other

/-- The part of a site that does not depend on its parent. -/
def core (r : SiteRef) : String × Span × Es.Ctx × List RefStep := (r.name, r.sp, r.ctx, r.steps)

theorem sw_quiet {par par' : SParent} (h : Quiet par) (h' : Quiet par') (c : Es.Ctx)
    (st : List RefStep) (x : Es) (hx : ∀ n s, x ≠ .ident n s) (hc : ∀ f a o s, x ≠ .call f a o s)
    (hm : ∀ o p k s, x ≠ .member o p k s) : sw .expr st par c x = sw .expr st par' c x := by
  have h1 := h.here st
  have h2 := h'.here st
  cases x <;>
    first
      | exact absurd rfl (hx _ _)
      | exact absurd rfl (hc _ _ _ _)
      | exact absurd rfl (hm _ _ _ _)
      | (simp only [sw, h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2, SParent.propsOf, SParent.valueOf,
          SParent.defaultInit]; done)

/-- Another parent of an expression changes only the parents of its references. -/
theorem sw_core {par par' : SParent} (h : Quiet par) (h' : Quiet par') (c : Es.Ctx) :
    ∀ (x : Es) (st : List RefStep),
      (sw .expr st par c x).map core = (sw .expr st par' c x).map core
  | .ident n s, st => rfl
  | .call f args o s, st => by
    simp only [sw, List.map_append]
    rw [sw_core h h' c f]
  | .member o p k s, st => by
    simp only [sw, List.map_append]
    rw [sw_core h h' c o]
  | .leaf .., st | .lit .., st | .node .., st | .new .., st | .assign .., st | .update .., st
  | .await .., st | .func .., st | .cls .., st | .field .., st | .method .., st
  | .staticBlock .., st | .objectPat .., st | .arrayPat .., st | .property .., st
  | .defaultVal .., st | .rest .., st | .varDecl .., st | .declarator .., st | .block .., st
  | .forStmt .., st | .forInOf .., st | .catchClause .., st | .switchStmt .., st
  | .labeled .., st | .importDecl .., st | .exportNamed .., st => by
    rw [sw_quiet h h' c st _ (by simp) (by simp) (by simp)]

/-- **Another parent of an expression changes only the parent of the reference at the root of the
    chain that is the whole expression** (const.runes-in-initializer, decl.runes). -/
theorem sw_parent {par par' : SParent} (h : Quiet par) (h' : Quiet par') (c : Es.Ctx) :
    ∀ (x : Es) (st : List RefStep) (r : SiteRef), r ∈ sw .expr st par c x →
      r ∈ sw .expr st par' c x ∨ (chainFrom st x = some (r.name, r.sp, r.steps) ∧ r.parent = par ∧
        { r with parent := par' } ∈ sw .expr st par' c x)
  | .ident n s, st, r, hr => by
    simp only [sw, List.mem_singleton] at hr ⊢
    subst hr
    exact .inr ⟨rfl, rfl, rfl⟩
  | .call f args o s, st, r, hr => by
    simp only [sw, List.mem_append] at hr ⊢
    rcases hr with hr | hr
    · rcases sw_parent h h' c f _ r hr with h1 | ⟨h1, h2, h3⟩
      · exact .inl (.inl h1)
      · exact .inr ⟨h1, h2, .inl h3⟩
    · exact .inl (.inr hr)
  | .member o p k s, st, r, hr => by
    simp only [sw, List.mem_append] at hr ⊢
    rcases hr with hr | hr
    · rcases sw_parent h h' c o _ r hr with h1 | ⟨h1, h2, h3⟩
      · exact .inl (.inl h1)
      · exact .inr ⟨h1, h2, .inl h3⟩
    · exact .inl (.inr hr)
  | .leaf .., st, r, hr | .lit .., st, r, hr | .node .., st, r, hr | .new .., st, r, hr
  | .assign .., st, r, hr | .update .., st, r, hr | .await .., st, r, hr | .func .., st, r, hr
  | .cls .., st, r, hr | .field .., st, r, hr | .method .., st, r, hr | .staticBlock .., st, r, hr
  | .objectPat .., st, r, hr | .arrayPat .., st, r, hr | .property .., st, r, hr
  | .defaultVal .., st, r, hr | .rest .., st, r, hr | .varDecl .., st, r, hr
  | .declarator .., st, r, hr | .block .., st, r, hr | .forStmt .., st, r, hr
  | .forInOf .., st, r, hr | .catchClause .., st, r, hr | .switchStmt .., st, r, hr
  | .labeled .., st, r, hr | .importDecl .., st, r, hr | .exportNamed .., st, r, hr => by
    rw [sw_quiet h h' c st _ (by simp) (by simp) (by simp)] at hr
    exact .inl hr

/-! ## The chain of a rune call -/

theorem keypath_suffix {n name : String} {st rest : List RefStep} (h : Keypath n st name rest) :
    ∃ pre, st = pre ++ rest := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @step _ p _ _ _ _ _ ih => obtain ⟨pre, rfl⟩ := ih; exact ⟨.member p :: pre, rfl⟩

/-- The keypath at an expression comes from the keypath at the object of its last member access. -/
theorem keypath_prev {n name : String} {s : RefStep} {st rest : List RefStep}
    (h : Keypath n st name rest) (hs : ∃ pre, st = pre ++ s :: rest) :
    ∃ name0 p, s = .member p ∧ Keypath n st name0 (s :: rest) ∧ name = name0 ++ "." ++ p ∧
      IsRuneName name := by
  induction h with
  | refl =>
    obtain ⟨pre, h⟩ := hs
    have := congrArg List.length h
    simp at this; omega
  | @step n p name st rest h1 h2 ih =>
    obtain ⟨pre, h⟩ := hs
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨pre, h3⟩ := keypath_suffix h2
      have : name = n ++ "." ++ p := by
        cases h2 with
        | refl => rfl
        | step _ h4 =>
          obtain ⟨pre', h5⟩ := keypath_suffix h4
          have := congrArg List.length h5
          simp at this; omega
      subst this
      exact ⟨n, p, rfl, .refl _ _, rfl, h1⟩
    | cons x pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨name0, q, h3, h4, h5, h6⟩ := ih ⟨pre, h⟩
      exact ⟨name0, q, h3, .step h1 h4, h5, h6⟩

theorem chain_suffix : ∀ (x : Es) (st : List RefStep) {n : String} {s : Span} {st' : List RefStep},
    chainFrom st x = some (n, s, st') → ∃ pre, st' = pre ++ st
  | .ident _ _, st, n, s, st', h => by
    simp only [chainFrom, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], h.2.2.symm⟩
  | .call f _ _ _, st, n, s, st', h => by
    simp only [chainFrom] at h
    obtain ⟨pre, rfl⟩ := chain_suffix f _ h
    exact ⟨pre ++ [_], List.append_cons ..⟩
  | .member o _ _ _, st, n, s, st', h => by
    simp only [chainFrom] at h
    obtain ⟨pre, rfl⟩ := chain_suffix o _ h
    exact ⟨pre ++ [_], List.append_cons ..⟩
  | .leaf .., st, n, s, st', h | .lit .., st, n, s, st', h | .node .., st, n, s, st', h
  | .new .., st, n, s, st', h | .assign .., st, n, s, st', h | .update .., st, n, s, st', h
  | .await .., st, n, s, st', h | .func .., st, n, s, st', h | .cls .., st, n, s, st', h
  | .field .., st, n, s, st', h | .method .., st, n, s, st', h | .staticBlock .., st, n, s, st', h
  | .objectPat .., st, n, s, st', h | .arrayPat .., st, n, s, st', h
  | .property .., st, n, s, st', h | .defaultVal .., st, n, s, st', h | .rest .., st, n, s, st', h
  | .varDecl .., st, n, s, st', h | .declarator .., st, n, s, st', h | .block .., st, n, s, st', h
  | .forStmt .., st, n, s, st', h | .forInOf .., st, n, s, st', h
  | .catchClause .., st, n, s, st', h | .switchStmt .., st, n, s, st', h
  | .labeled .., st, n, s, st', h | .importDecl .., st, n, s, st', h
  | .exportNamed .., st, n, s, st', h => by simp [chainFrom] at h

/-- The expression of a chain at which the keypath of a rune arrives is the identifier with the
    member accesses of that keypath (`RunePath`). -/
theorem chain_path : ∀ (x : Es) (st : List RefStep) {n name : String} {s : Span}
    {st' : List RefStep}, chainFrom st x = some (n, s, st') → Keypath n st' name st →
      RunePath x n s name
  | .ident m sp, st, n, name, s, st', h, hk => by
    simp only [chainFrom, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hk with
    | refl => exact .ident _ _
    | step _ h4 =>
      obtain ⟨pre', h5⟩ := keypath_suffix h4
      have := congrArg List.length h5
      simp at this; omega
  | .call f args o sp, st, n, name, s, st', h, hk => by
    simp only [chainFrom] at h
    obtain ⟨pre, hp⟩ := chain_suffix f _ h
    obtain ⟨_, _, h1, _⟩ := keypath_prev hk ⟨pre, hp⟩
    cases h1
  | .member o pr k sp, st, n, name, s, st', h, hk => by
    simp only [chainFrom] at h
    obtain ⟨pre, hp⟩ := chain_suffix o _ h
    obtain ⟨name0, p, h1, h2, rfl, h4⟩ := keypath_prev hk ⟨pre, hp⟩
    exact .member (chain_path o _ h h2) (memberStep_some.mpr h1) h4
  | .leaf .., st, n, name, s, st', h, _ | .lit .., st, n, name, s, st', h, _
  | .node .., st, n, name, s, st', h, _ | .new .., st, n, name, s, st', h, _
  | .assign .., st, n, name, s, st', h, _ | .update .., st, n, name, s, st', h, _
  | .await .., st, n, name, s, st', h, _ | .func .., st, n, name, s, st', h, _
  | .cls .., st, n, name, s, st', h, _ | .field .., st, n, name, s, st', h, _
  | .method .., st, n, name, s, st', h, _ | .staticBlock .., st, n, name, s, st', h, _
  | .objectPat .., st, n, name, s, st', h, _ | .arrayPat .., st, n, name, s, st', h, _
  | .property .., st, n, name, s, st', h, _ | .defaultVal .., st, n, name, s, st', h, _
  | .rest .., st, n, name, s, st', h, _ | .varDecl .., st, n, name, s, st', h, _
  | .declarator .., st, n, name, s, st', h, _ | .block .., st, n, name, s, st', h, _
  | .forStmt .., st, n, name, s, st', h, _ | .forInOf .., st, n, name, s, st', h, _
  | .catchClause .., st, n, name, s, st', h, _ | .switchStmt .., st, n, name, s, st', h, _
  | .labeled .., st, n, name, s, st', h, _ | .importDecl .., st, n, name, s, st', h, _
  | .exportNamed .., st, n, name, s, st', h, _ => by simp [chainFrom] at h

/-- **If the last step of the chain of an expression is the call of a rune keypath, the expression is
    the call of that rune** (const.runes-in-initializer: "as the initializer"). -/
theorem chain_call {x : Es} {n name : String} {s : Span} {st : List RefStep} {spr : List Bool}
    {o a : Bool} (h : chainFrom [] x = some (n, s, st))
    (hk : Keypath n st name [.callee spr o a]) :
    ∃ callee args o' cs, x = .call callee args o' cs ∧ RunePath callee n s name := by
  obtain ⟨pre, hp⟩ := keypath_suffix hk
  cases x with
  | ident m sp =>
    simp only [chainFrom, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.2] at hp
    have := congrArg List.length hp
    simp at this
  | call f args o' cs =>
    simp only [chainFrom] at h
    obtain ⟨pre', hp'⟩ := chain_suffix f _ h
    rw [hp] at hp'
    have h2 := (List.append_inj' hp' rfl).2
    rw [h2] at hk
    exact ⟨f, args, o', cs, rfl, chain_path f _ h hk⟩
  | member ob pr k sp =>
    simp only [chainFrom] at h
    obtain ⟨pre', hp'⟩ := chain_suffix ob _ h
    rw [hp] at hp'
    have h2 := (List.append_inj' hp' rfl).2
    cases k <;> simp [memberStep] at h2
  | _ => simp [chainFrom] at h

/-- The reference at the root of a rune keypath in an expression (sec-getrunename). -/
theorem path_site {e : Es} {n name : String} {s : Span} (h : RunePath e n s name) :
    ∀ (m : SMode) (st : List RefStep) (par : SParent) (c : Es.Ctx), m ≠ .decl →
      ∃ st', ⟨n, s, c, st', par⟩ ∈ sw m st par c e ∧ Keypath n st' name st := by
  induction h with
  | ident n s =>
    intro m st par c hm
    exact ⟨st, by cases m <;> first | exact absurd rfl hm | simp [sw], .refl _ _⟩
  | @member o n name p s msp pr k _ hk hrn ih =>
    intro m st par c hm
    obtain ⟨st', h1, h2⟩ := ih .expr (memberStep k :: st) par c (by simp)
    refine ⟨st', ?_, ?_⟩
    · cases m <;> first
        | exact absurd rfl hm
        | (simp only [sw]; exact List.mem_append_left _ h1)
    · rw [memberStep_some.mp hk] at h2
      exact h2.snoc hrn

/-! ## The declarators of a declaration at the top level of a script -/

/-- The marker `top` of a declaration changes only the parents of its references. -/
theorem swDecls_core (k : VarKind) (c : Es.Ctx) (top top' : Bool) : ∀ ds : List Es,
    (swDecls k top c ds).map core = (swDecls k top' c ds).map core
  | [] => rfl
  | d :: ds => by
    have ih := swDecls_core k c top top' ds
    cases d with
    | declarator t i s =>
      simp only [swDecls, List.map_append, ih]
      congr 2
      induction i with
      | nil => rfl
      | cons x i ihi =>
        simp only [swList, List.map_append, ihi]
        rw [sw_core (quiet_init k (targetOf t) top) (quiet_init k (targetOf t) top') c x []]
    | _ => simp only [swDecls, List.map_append, ih]

/-- The references of the only initializer of a declarator are references of the declaration. -/
theorem init_sub {k : VarKind} {c : Es.Ctx} {top : Bool} {t x : Es} {s : Span} :
    ∀ {ds : List Es}, .declarator t [x] s ∈ ds →
      sw .expr [] (.declInit k (targetOf t) top) c x ⊆ swDecls k top c ds
  | d :: ds, h, r, hr => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [swDecls, swList, List.mem_append]
      exact .inl (.inr (.inl hr))
    · have := init_sub (k := k) (c := c) (top := top) h hr
      cases d <;> (simp only [swDecls, List.mem_append]; exact .inr this)

end SvelteStatic.Pkg10TemplateTags05
