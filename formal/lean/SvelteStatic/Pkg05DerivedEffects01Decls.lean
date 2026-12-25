/-
  Annex D.5 (SvelteStatic), package 05-derived-effects-01: the walk `walk` declares every binding
  of every declarator of a tree, with the function that contains it and with its initializer.
  With it, a derived variable is defined on the syntax tree (`DerivedVar`: a name bound by the
  pattern of a declarator whose initializer is a rune call of `$derived` or `$derived.by`), and the
  declaration that the analysis records for it is exact (`DerivedVar.decl`, `isDerivedInit_iff`).
-/
import SvelteStatic.Pkg05DerivedEffects01Runes

namespace SvelteStatic.Pkg05DerivedEffects01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- Whether a mode of `walk` is that of a binding pattern (sec-scope-tree). -/
def isDeclMode : Es.Mode → Bool
  | .decl _ _ => true
  | _ => false

/-- A position of `walk` (sec-scope-tree): a node read in a mode, or a declarator of a declaration
    of kind `k`. -/
inductive WPos where
  | node (m : Es.Mode) (c : Es.Ctx) (e : Es)
  | decl (k : VarKind) (c : Es.Ctx) (e : Es)

/-- The node of a position. -/
def WPos.e : WPos → Es
  | .node _ _ e | .decl _ _ e => e

/-- The items that `walk` records in a position (sec-scope-tree). -/
def WPos.items : WPos → List Item
  | .node m c e => walk m c e
  | .decl k c e => walkDecls k c [e]

/-- The context of a position. -/
def WPos.ctx : WPos → Es.Ctx
  | .node _ c _ | .decl _ c _ => c

/-- The node is not a declarator of a `VariableDeclaration` (ECMA-262 VariableDeclarator). -/
def NotOfVarDecl (e : Es) (anc : List Es) : Prop :=
  (∃ t i s, e = .declarator t i s) → ∀ k ds s rest, anc ≠ .varDecl k ds s :: rest

/-- The invariant of a position at an occurrence with ancestors `anc`: the functions of the context
    are the function ancestors (derived.referenced-locally), and a declarator is read as one of its
    `VariableDeclaration`. -/
def WPos.Inv (base : List Span) (P : WPos) (anc : List Es) : Prop :=
  P.ctx.encl.map (·.sp) = funcSpans anc ++ base ∧
  match P with
  | .node m _ e => wf (isDeclMode m) e = true ∧ NotOfVarDecl e anc
  | .decl k _ e => wf false e = true ∧ ∃ t i s, e = .declarator t i s ∧
      ∃ ds dsp rest, anc = .varDecl k ds dsp :: rest

theorem sub_walkList {m : Es.Mode} {c : Es.Ctx} : ∀ {es : List Es} {y : Es}, y ∈ es →
    walk m c y ⊆ walkList m c es
  | e :: es, y, h => by
    intro r hr
    simp only [walkList, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hr
    · exact .inr (sub_walkList h hr)

theorem sub_walkDecls {k : VarKind} {c : Es.Ctx} : ∀ {ds : List Es} {y : Es}, y ∈ ds →
    (∃ t i s, y = .declarator t i s) → walkDecls k c [y] ⊆ walkDecls k c ds
  | e :: ds, y, h, hd => by
    intro r hr
    obtain ⟨t, i, s, rfl⟩ := hd
    rcases List.mem_cons.mp h with h | h
    · subst h
      simp only [walkDecls, List.append_nil] at hr ⊢
      exact List.mem_append_left _ hr
    · have := sub_walkDecls h ⟨t, i, s, rfl⟩ hr
      cases e <;> simp only [walkDecls] <;> exact List.mem_append_right _ this

/-- The mode in which the elements of a pattern are read. (sec-assignments) -/
def patMode (m : Es.Mode) : Es.Mode :=
  match m.base with
  | .expr => .assign .assign false true
  | .assign r h _ => .assign r h true
  | b => b

theorem isDecl_patMode (m : Es.Mode) : isDeclMode (patMode m) = isDeclMode m := by
  cases m <;> rfl

theorem isDecl_base (m : Es.Mode) : isDeclMode m.base = isDeclMode m := by cases m <;> rfl

/-- The mode in which the object of a member access is read. (sec-assignments) -/
def objMode : Es.Mode → Es.Mode
  | .assign _ _ _ | .compound => .memberRoot true false
  | .memberRoot mu ur => .memberRoot mu ur
  | .updateOp => .memberRoot true true
  | _ => .memberRoot false false

theorem isDecl_objMode (m : Es.Mode) : isDeclMode (objMode m) = false := by cases m <;> rfl

section Step

variable {base : List Span}

/-- **The walk reads every child of a node that it reads** (sec-scope-tree): the declarators of a
    declaration as such, every other child as a node. -/
theorem wstep {P : WPos} {anc : List Es} {y : Es} (hp : P.Inv base anc)
    (hne : ∀ ls s, P.e ≠ .exportNamed ls s) (hy : y ∈ Es.children P.e) :
    ∃ Q : WPos, Q.e = y ∧ Q.items ⊆ P.items ∧ Q.Inv base (P.e :: anc) := by
  obtain ⟨he, hk⟩ := hp
  by_cases hv : ∃ k ds s, P.e = .varDecl k ds s
  · obtain ⟨k, ds, s, hv⟩ := hv
    cases P with
    | decl k' c e =>
      obtain ⟨_, t, i, s, h1, _⟩ := hk
      simp_all [WPos.e]
    | node m c e =>
      simp only [WPos.e] at hv; subst hv
      obtain ⟨hw, _⟩ := hk
      simp only [WPos.e, Es.children] at hy
      simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw
      have hd : ∃ t i s, y = .declarator t i s := by
        have := hw.1.2 y hy
        cases y <;> simp at this
        exact ⟨_, _, _, rfl⟩
      refine ⟨.decl k c y, rfl, fun r hr => ?_, he, mem_wfL hw.2 y hy, ?_⟩
      · cases m <;> first
          | (simp [isDeclMode] at hw; done)
          | (simp only [WPos.items, walk]; exact sub_walkDecls hy hd hr)
      · obtain ⟨t, i, s, rfl⟩ := hd
        exact ⟨t, i, s, rfl, _, _, _, rfl⟩
  · have hnd2 : NotOfVarDecl y (P.e :: anc) := by
      rintro - k ds s rest h
      simp only [List.cons.injEq] at h
      exact hv ⟨k, ds, s, h.1⟩
    cases P with
    | decl k c e =>
      obtain ⟨hw, t, i, s, h1, _⟩ := hk
      subst h1
      simp only [WPos.e, WPos.ctx, Es.children] at *
      simp only [wf, Bool.and_eq_true] at hw
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨.node (.decl (Es.varForm k) i) c y, rfl, fun r hr => by
          simp only [WPos.items, walkDecls, List.append_nil] at hr ⊢
          exact List.mem_append_left _ hr, he, hw.1.2, hnd2⟩
      · exact ⟨.node .expr c y, rfl, fun r hr => by
          simp only [WPos.items, walkDecls, List.append_nil] at hr ⊢
          exact List.mem_append_right _ (sub_walkList hy hr), he, mem_wfL hw.2 y hy, hnd2⟩
    | node m c e =>
      obtain ⟨hw, _⟩ := hk
      simp only [WPos.e, WPos.ctx] at *
      cases e with
      | ident n s => simp [Es.children] at hy
      | leaf t s => simp [Es.children] at hy
      | lit t s => simp [Es.children] at hy
      | importDecl _ _ _ s => simp [Es.children] at hy
      | exportNamed ls s => exact absurd rfl (hne ls s)
      | varDecl k ds s => exact absurd ⟨k, ds, s, rfl⟩ hv
      | objectPat ps s =>
        simp only [Es.children] at hy
        simp only [wf] at hw
        refine ⟨.node (patMode m) c y, rfl, fun r hr => ?_, he, ?_, hnd2⟩
        · cases m <;> simp only [WPos.items, walk, Es.Mode.base] <;> exact sub_walkList hy hr
        · rw [isDecl_patMode]; exact mem_wfL hw y hy
      | arrayPat ps s =>
        simp only [Es.children] at hy
        simp only [wf] at hw
        refine ⟨.node (patMode m) c y, rfl, fun r hr => ?_, he, ?_, hnd2⟩
        · cases m <;> simp only [WPos.items, walk, Es.Mode.base] <;> exact sub_walkList hy hr
        · rw [isDecl_patMode]; exact mem_wfL hw y hy
      | rest a s =>
        simp only [wf] at hw
        obtain rfl : y = a := by simpa [Es.children] using hy
        exact ⟨.node m.base c y, rfl, fun r hr => by simpa only [WPos.items, walk] using hr, he,
          by rw [isDecl_base]; exact hw, hnd2⟩
      | property ke v s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_append.mp hy with hy | hy
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            simp only [WPos.items, walk]; exact List.mem_append_left _ (sub_walkList hy hr), he,
            mem_wfL hw.1 y hy, hnd2⟩
        · obtain rfl : y = v := by simpa using hy
          exact ⟨.node m.base c y, rfl, fun r hr => by
            simp only [WPos.items, walk]; exact List.mem_append_right _ hr, he,
            by rw [isDecl_base]; exact hw.2, hnd2⟩
      | defaultVal t v s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_cons.mp hy with rfl | hy
        · cases m with
          | decl f i => exact ⟨.node (.decl f i) { c with bindable := isBindableCall v } y, rfl,
              fun r hr => by simp only [WPos.items, walk]; exact List.mem_append_left _ hr, he,
              hw.1, hnd2⟩
          | _ => exact ⟨.node (Es.Mode.base _) c y, rfl,
              fun r hr => by simp only [WPos.items, walk]; exact List.mem_append_left _ hr, he,
              by rw [isDecl_base]; exact hw.1, hnd2⟩
        · obtain rfl : y = v := by simpa using hy
          cases m with
          | decl f i => exact ⟨.node .expr { c with propsDefault := c.propsDefault || isPropsInit i } y,
              rfl, fun r hr => by simp only [WPos.items, walk]; exact List.mem_append_right _ hr, he,
              hw.2, hnd2⟩
          | _ => exact ⟨.node .expr c y, rfl,
              fun r hr => by simp only [WPos.items, walk]; exact List.mem_append_right _ hr, he,
              hw.2, hnd2⟩
      | node t ks s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        exact ⟨.node .expr c y, rfl, fun r hr => by
          cases m <;> first
            | (simp [isDeclMode] at hw; done)
            | (simp only [WPos.items, walk]; exact sub_walkList hy hr), he, mem_wfL hw.2 y hy, hnd2⟩
      | call f args o s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_left _ hr), he, hw.1.2, hnd2⟩
        · exact ⟨.node .expr (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c) y, rfl,
            fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ (sub_walkList hy hr)),
            by simp only [WPos.ctx]; rw [encl_tracked]; exact he, mem_wfL hw.2 y hy, hnd2⟩
      | new f args s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]
                 exact List.mem_append_left _ (List.mem_append_right _ hr)), he, hw.1.2, hnd2⟩
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ (sub_walkList hy hr)),
            he, mem_wfL hw.2 y hy, hnd2⟩
      | member o pr k s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨.node (objMode m) c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_left _ hr), he,
              by rw [isDecl_objMode]; exact hw.1.2, hnd2⟩
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ (sub_walkList hy hr)),
            he, mem_wfL hw.2 y hy, hnd2⟩
      | assign op t v s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨.node (if op == "=" then .assign .assign false false else .compound) c y, rfl,
            fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]
                 refine List.mem_append_left _ ?_
                 simp only [WPos.items] at hr
                 split at hr <;> split <;> simp_all), he,
            by split <;> exact hw.1.2, hnd2⟩
        · obtain rfl : y = v := by simpa using hy
          exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ hr), he, hw.2, hnd2⟩
      | update t s =>
        simp only [wf, Bool.and_eq_true] at hw
        obtain rfl : y = t := by simpa [Es.children] using hy
        exact ⟨.node .updateOp c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact hr), he, hw.2, hnd2⟩
      | await a s =>
        simp only [wf, Bool.and_eq_true] at hw
        obtain rfl : y = a := by simpa [Es.children] using hy
        exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ hr), he, hw.2, hnd2⟩
      | func k n ps body eb s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        have he' : s :: (c.encl.map (·.sp)) = funcSpans (.func k n ps body eb s :: anc) ++ base := by
          rw [funcSpans_func, he]; rfl
        rcases List.mem_append.mp hy with hy | hy
        · exact ⟨.node (.decl .parameter []) (((if k == .expression && !n.isEmpty then
              c.push ⟨s, .fnName⟩ else c).enterFn s (k == .arrow)).push ⟨s, .fnParams⟩) y, rfl,
            fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]
                 exact List.mem_append_left _ (List.mem_append_right _ (sub_walkList hy hr))),
            by simp only [WPos.ctx, Ctx.push, Ctx.enterFn, List.map_cons]
               rw [← he']; congr 2; split <;> rfl, mem_wfL hw.1.2 y hy, hnd2⟩
        · exact ⟨.node .expr ((((if k == .expression && !n.isEmpty then
              c.push ⟨s, .fnName⟩ else c).enterFn s (k == .arrow)).push ⟨s, .fnParams⟩).enter
                ⟨s, .fnBody⟩ (k == .arrow) eb) y, rfl,
            fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]
                 exact List.mem_append_right _ (sub_walkList hy hr)),
            by simp only [WPos.ctx, Ctx.push, Ctx.enterFn, Ctx.enter, List.map_cons]
               rw [← he']; congr 2; split <;> rfl, mem_wfL hw.2 y hy, hnd2⟩
      | cls d n sup ms s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        have hx : ((if !d && !n.isEmpty then c.push ⟨s, .classScope⟩ else c).push
            ⟨s, .classBody⟩).encl.map (·.sp) = funcSpans (.cls d n sup ms s :: anc) ++ base := by
          simp only [Ctx.push]
          rw [← show _ = funcSpans (.cls d n sup ms s :: anc) ++ base from he]
          split <;> rfl
        rcases List.mem_append.mp hy with hy | hy
        · exact ⟨.node .expr _ y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]
                 exact List.mem_append_left _ (List.mem_append_right _ (sub_walkList hy hr))),
            hx, mem_wfL hw.1.2 y hy, hnd2⟩
        · exact ⟨.node .expr _ y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]
                 exact List.mem_append_right _ (sub_walkList hy hr)),
            hx, mem_wfL hw.2 y hy, hnd2⟩
      | field sta k ke v s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_append.mp hy with hy | hy
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_left _ (sub_walkList hy hr)),
            he, mem_wfL hw.1.2 y hy, hnd2⟩
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ (sub_walkList hy hr)),
            he, mem_wfL hw.2 y hy, hnd2⟩
      | method k sta key ke f s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_append.mp hy with hy | hy
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_left _ (sub_walkList hy hr)),
            he, mem_wfL hw.1.2 y hy, hnd2⟩
        · obtain rfl : y = f := by simpa using hy
          exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ hr),
            he, hw.2, hnd2⟩
      | staticBlock body s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        exact ⟨.node .expr (c.enter ⟨s, .staticBlock⟩ false) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact sub_walkList hy hr),
            he, mem_wfL hw.2 y hy, hnd2⟩
      | declarator t i s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨.node (.decl .let_ i) c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_left _ hr),
            he, hw.1.2, hnd2⟩
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ (sub_walkList hy hr)),
            he, mem_wfL hw.2 y hy, hnd2⟩
      | block body s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        exact ⟨.node .expr (c.push ⟨s, .block⟩) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact sub_walkList hy hr),
            he, mem_wfL hw.2 y hy, hnd2⟩
      | forStmt h bd s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_append.mp hy with hy | hy
        · exact ⟨.node .expr (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_left _ (sub_walkList hy hr)),
            he, mem_wfL hw.1.2 y hy, hnd2⟩
        · obtain rfl : y = bd := by simpa using hy
          exact ⟨.node .expr (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ hr),
            he, hw.2, hnd2⟩
      | forInOf aw l rt bd s =>
        simp only [Es.children, List.mem_cons, List.not_mem_nil, or_false] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases hy with rfl | rfl | rfl
        · exact ⟨.node (.assign .assign true false) (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]
                 exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))),
            he, hw.1.1.2, hnd2⟩
        · exact ⟨.node .expr (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]
                 exact List.mem_append_left _ (List.mem_append_right _ hr)),
            he, hw.1.2, hnd2⟩
        · exact ⟨.node .expr (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ hr),
            he, hw.2, hnd2⟩
      | catchClause ps bd s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_append.mp hy with hy | hy
        · exact ⟨.node (.decl .catchParameter []) (c.push ⟨s, .catchScope⟩) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_left _ (sub_walkList hy hr)),
            he, mem_wfL hw.1.2 y hy, hnd2⟩
        · exact ⟨.node .expr (c.push ⟨s, .catchScope⟩) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ (sub_walkList hy hr)),
            he, mem_wfL hw.2 y hy, hnd2⟩
      | switchStmt d cs s =>
        simp only [Es.children] at hy
        simp only [wf, Bool.and_eq_true] at hw
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨.node .expr c y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_left _ hr),
            he, hw.1.2, hnd2⟩
        · exact ⟨.node .expr (c.push ⟨s, .switchScope⟩) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ (sub_walkList hy hr)),
            he, mem_wfL hw.2 y hy, hnd2⟩
      | labeled d bd s =>
        simp only [wf, Bool.and_eq_true] at hw
        obtain rfl : y = bd := by simpa [Es.children] using hy
        exact ⟨.node .expr (c.label d s) y, rfl, fun r hr => by
            cases m <;> first
              | (simp [isDeclMode] at hw; done)
              | (simp only [WPos.items, walk]; exact List.mem_append_right _ hr),
            by simp only [WPos.ctx]; rw [Es.Ctx.label_encl]; exact he, hw.2, hnd2⟩

theorem wreach_aux {e x : Es} {anc anc' : List Es} (h : Under e anc x anc') :
    ∀ P : WPos, P.e = e → P.Inv base anc → wf true e = true ∨ wf false e = true →
      (NotSpec anc' ∨ ∀ n s, x ≠ .ident n s) →
      ∃ Q : WPos, Q.e = x ∧ Q.items ⊆ P.items ∧ Q.Inv base anc' := by
  induction h with
  | refl => exact fun P he hi _ _ => ⟨P, he, fun _ h => h, hi⟩
  | @kid e y x anc anc' hy hu ih =>
    intro P he hi hw hn
    subst he
    by_cases hx : ∃ ls s, P.e = .exportNamed ls s
    · obtain ⟨ls, s, hx⟩ := hx
      exfalso
      rw [hx] at hy hu hw
      simp only [wf, Bool.and_eq_true, List.all_eq_true, Bool.not_true, Bool.false_eq_true,
        false_and, false_or] at hw
      have := hw.2 y hy
      cases y <;> simp at this
      cases hu with
      | refl => exact hn.elim id (fun h => h _ _ rfl)
      | kid hz _ => simp [Es.children] at hz
    · obtain ⟨Q, hQ, hsub, hinv⟩ := wstep hi (fun ls s h => hx ⟨ls, s, h⟩) hy
      obtain ⟨R, hR, hsub', hinv'⟩ := ih Q hQ hinv (by
        have := hinv.2
        cases Q with
        | node m c e =>
          simp only [WPos.e] at hQ; subst hQ
          have h1 := this.1
          cases hd : isDeclMode m <;> rw [hd] at h1 <;> simp [h1]
        | decl k c e => simp only [WPos.e] at hQ; subst hQ; exact .inr this.1) hn
      exact ⟨R, hR, fun r hr => hsub (hsub' hr), hinv'⟩

end Step

mutual

/-- Every identifier that a binding pattern binds is declared, with the span of the identifier, the
    form and the initializer of the declaration, in its scope chain and its function
    (sec-scope-tree item 4, sec-derived-variables). -/
theorem walk_bound : ∀ (e : Es) (f : DeclForm) (i : List Es) (c : Es.Ctx) (n : String) (s : Span),
    (n, s) ∈ boundIds e → ∃ c', Item.decl n s f c' i ∈ walk (.decl f i) c e ∧
      c'.chain = c.chain ∧ c'.encl = c.encl
  | .ident n' s', f, i, c, n, s, h => by
    simp only [boundIds, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨c, by simp [walk], rfl, rfl⟩
  | .objectPat ps _, f, i, c, n, s, h => by
    obtain ⟨c', h1, h2⟩ := walkList_bound ps f i c n s (by simpa [boundIds] using h)
    exact ⟨c', by simpa [walk, Es.Mode.base] using h1, h2⟩
  | .arrayPat ps _, f, i, c, n, s, h => by
    obtain ⟨c', h1, h2⟩ := walkList_bound ps f i c n s (by simpa [boundIds] using h)
    exact ⟨c', by simpa [walk, Es.Mode.base] using h1, h2⟩
  | .property ke v _, f, i, c, n, s, h => by
    obtain ⟨c', h1, h2⟩ := walk_bound v f i c n s (by simpa [boundIds] using h)
    exact ⟨c', by simp only [walk, Es.Mode.base]; exact List.mem_append_right _ h1, h2⟩
  | .defaultVal t v _, f, i, c, n, s, h => by
    obtain ⟨c', h1, h2⟩ := walk_bound t f i { c with bindable := isBindableCall v } n s
      (by simpa [boundIds] using h)
    exact ⟨c', by simp only [walk]; exact List.mem_append_left _ h1, h2⟩
  | .rest a _, f, i, c, n, s, h => by
    obtain ⟨c', h1, h2⟩ := walk_bound a f i c n s (by simpa [boundIds] using h)
    exact ⟨c', by simpa [walk, Es.Mode.base] using h1, h2⟩
  | .leaf .., _, _, _, _, _, h | .lit .., _, _, _, _, _, h | .node .., _, _, _, _, _, h
  | .call .., _, _, _, _, _, h | .new .., _, _, _, _, _, h | .member .., _, _, _, _, _, h
  | .assign .., _, _, _, _, _, h | .update .., _, _, _, _, _, h | .await .., _, _, _, _, _, h
  | .func .., _, _, _, _, _, h | .cls .., _, _, _, _, _, h | .field .., _, _, _, _, _, h
  | .method .., _, _, _, _, _, h | .staticBlock .., _, _, _, _, _, h
  | .varDecl .., _, _, _, _, _, h | .declarator .., _, _, _, _, _, h
  | .block .., _, _, _, _, _, h | .forStmt .., _, _, _, _, _, h | .forInOf .., _, _, _, _, _, h
  | .catchClause .., _, _, _, _, _, h | .switchStmt .., _, _, _, _, _, h
  | .labeled .., _, _, _, _, _, h | .importDecl .., _, _, _, _, _, h
  | .exportNamed .., _, _, _, _, _, h => by simp [boundIds] at h

/-- `walk_bound` for the elements of a pattern. (sec-scope-tree item 4) -/
theorem walkList_bound : ∀ (es : List Es) (f : DeclForm) (i : List Es) (c : Es.Ctx) (n : String)
    (s : Span), (n, s) ∈ boundIdsL es → ∃ c', Item.decl n s f c' i ∈ walkList (.decl f i) c es ∧
      c'.chain = c.chain ∧ c'.encl = c.encl
  | [], _, _, _, _, _, h => by simp [boundIdsL] at h
  | e :: es, f, i, c, n, s, h => by
    simp only [boundIdsL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨c', h1, h2⟩ := walk_bound e f i c n s h
      exact ⟨c', by simp only [walkList]; exact List.mem_append_left _ h1, h2⟩
    · obtain ⟨c', h1, h2⟩ := walkList_bound es f i c n s h
      exact ⟨c', by simp only [walkList]; exact List.mem_append_right _ h1, h2⟩

end

/-- The initializer `i` is a rune call of `$derived` or `$derived.by` (sec-derived-syntax). -/
def IsDerivedCall (p : Prog) (i : List Es) : Prop :=
  ∃ r s callee args o cs, (r = .derived ∨ r = .derivedBy) ∧ i = [.call callee args o cs] ∧
    RuneCallee r s callee ∧ p.runeAt s = true

/-- The test of `check` for a derived declarator is exact (sec-derived-syntax). -/
theorem isDerivedInit_iff {p : Prog} {i : List Es} : p.isDerivedInit i = true ↔ IsDerivedCall p i := by
  constructor
  · intro h
    unfold Prog.isDerivedInit at h
    split at h
    · rename_i f args o cs
      unfold derivedCallee at h
      split at h
      · exact ⟨.derived, _, _, _, _, _, .inl rfl, rfl, rfl, by simpa using h⟩
      · exact ⟨.derivedBy, _, _, _, _, _, .inr rfl, rfl, ⟨_, rfl⟩, by simpa using h⟩
      · simp at h
    · cases h
  · rintro ⟨r, s, callee, args, o, cs, hr, rfl, hc, hs⟩
    rcases hr with rfl | rfl
    · simp only [RuneCallee] at hc; subst hc
      simpa [Prog.isDerivedInit, derivedCallee] using hs
    · obtain ⟨ms, rfl⟩ := hc
      simpa [Prog.isDerivedInit, derivedCallee] using hs

/-- **A variable declared by a declarator** (sec-scope-tree item 4): the pattern of a declarator
    with the initializer `i`, of a declaration of kind `k`, binds the name `n` at the span `b`; the
    declarator occurs in the fragment `f` with the ancestors `anc`. -/
def DeclaredVar (p : Prog) (f : Frag) (n : String) (b : Span) (k : VarKind) (i anc : List Es) :
    Prop :=
  ∃ t dsp ds vsp rest, anc = .varDecl k ds vsp :: rest ∧ Occ p f (.declarator t i dsp) anc ∧
    (n, b) ∈ boundIds t

/-- **A derived variable** (sec-derived-syntax, sec-derived-variables): a variable, destructured or
    not, of a declarator whose initializer is a rune call of `$derived` or `$derived.by`. -/
def DerivedVar (p : Prog) (f : Frag) (n : String) (b : Span) (k : VarKind) (anc : List Es) : Prop :=
  ∃ i, DeclaredVar p f n b k i anc ∧ IsDerivedCall p i

/-- The analysis declares every variable of a declarator, with its form, its initializer and the
    function that contains it (sec-scope-tree item 4). -/
theorem DeclaredVar.decl {p : Prog} {f : Frag} {n : String} {b : Span} {k : VarKind}
    {i anc : List Es} (hw : p.ok = true) (h : DeclaredVar p f n b k i anc) :
    ∃ d ∈ p.decls, d.name = n ∧ d.sp = b ∧ d.form = Es.varForm k ∧ d.init = i ∧
      d.ctx.encl.map (·.sp) = funcSpans anc ++ f.ctx.encl.map (·.sp) := by
  obtain ⟨t, dsp, ds, vsp, rest, rfl, hocc, hb⟩ := h
  have hwf : wf f.role.isPattern f.root = true := by
    simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hw
    exact hw.1.1.1.1.1 f hocc.1
  obtain ⟨Q, hQ, hsub, hinv⟩ := wreach_aux (base := f.ctx.encl.map (·.sp)) hocc.2
    (.node f.role.wmode f.ctx f.root) rfl
    ⟨rfl, by
      have : isDeclMode f.role.wmode = f.role.isPattern := by cases f.role <;> rfl
      rw [this]; exact hwf, fun _ k ds s rest h => by cases h⟩
    (by cases hd : f.role.isPattern <;> rw [hd] at hwf <;> simp [hwf]) (.inr (by simp))
  cases Q with
  | node m c e =>
    simp only [WPos.e] at hQ; subst hQ
    exact absurd rfl (hinv.2.2 ⟨_, _, _, rfl⟩ _ _ _ _)
  | decl k' c e =>
    simp only [WPos.e] at hQ; subst hQ
    obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := hinv.2
    cases h1
    obtain ⟨c', hm, _, he⟩ := walk_bound t (Es.varForm k) i c n b hb
    refine ⟨⟨n, b, Es.varForm k, c', i⟩, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · refine List.mem_filterMap.mpr ⟨.decl n b (Es.varForm k) c' i, List.mem_flatMap.mpr ⟨f, hocc.1, hsub ?_⟩, rfl⟩
      simp only [WPos.items, walkDecls, List.append_nil]
      exact List.mem_append_left _ hm
    · simp only; rw [he]; exact hinv.1

end SvelteStatic.Pkg05DerivedEffects01
