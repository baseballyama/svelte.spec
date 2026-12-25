/-
  Annex D.5 (SvelteStatic): the sites of the runes of a Svelte module are references of the scope
  analysis (sec-identifier-resolution, sec-scope-tree item 4, sec-rune-references,
  state.rune.shadowed).

  `moduleRuneDiags` (SvelteStatic/ModRunes.lean) decides whether an identifier is a rune reference
  with the declarations of the existing scope analysis `analyze` (SvelteStatic/EsScope.lean) and
  the scope chain that its own walk `sw` records. This file proves that the two walks agree: every
  site that `sw` records is a reference that `walk` records for the same identifier (name and
  span) with the same scope chain (`siteRefs_walk`). So a site is a rune reference exactly when
  the reference of the scope analysis at that identifier resolves to no binding
  (`isModRuneRef_walk`), and every diagnostic of the runes of a module is at a free reference of
  the scope analysis whose name is a base rune name (`moduleRuneDiags_walk`). The ECMAScript syntax
  tree stays a parameter.
-/
import SvelteStatic.ModRunesTheorems

namespace SvelteStatic

open SvelteCore

namespace Es

/-- Whether a mode of `walk` is the mode of a binding pattern (sec-scope-tree item 4: the
    identifiers of a pattern of a declaration are declarations, not references). -/
def Mode.isDecl : Mode → Bool
  | .decl _ _ => true
  | _ => false

/-- Whether a mode of `sw` is the mode of a binding pattern (sec-scope-tree item 4). -/
def SMode.isDecl : SMode → Bool
  | .decl => true
  | _ => false

/-- `r` has a reference of the scope analysis among the items `A`: the same name and span, and
    the same scope chain (sec-identifier-resolution). -/
def SimRef (r : SiteRef) (A : List Item) : Prop :=
  ∃ x ∈ refs A, x.name = r.name ∧ x.sp = r.sp ∧ x.ctx.chain = r.ctx.chain

theorem refs_append (A B : List Item) : refs (A ++ B) = refs A ++ refs B := by
  simp [refs, List.filterMap_append]

theorem SimRef.left {r : SiteRef} {A : List Item} (B : List Item) (h : SimRef r A) :
    SimRef r (A ++ B) := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, by rw [refs_append]; exact List.mem_append_left _ hx, h⟩

theorem SimRef.right {r : SiteRef} {B : List Item} (A : List Item) (h : SimRef r B) :
    SimRef r (A ++ B) := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, by rw [refs_append]; exact List.mem_append_right _ hx, h⟩

theorem simRef_ref {n : String} {sp : Span} {c c' : Ctx} {st : List RefStep} {par : SParent}
    {ro : RefRole} {h u p : Bool} (hc : c.chain = c'.chain) :
    SimRef ⟨n, sp, c, st, par⟩ [Item.ref n sp ro c' h u p] :=
  ⟨⟨n, sp, ro, c', h, u, p⟩, by simp [refs], rfl, rfl, hc.symm⟩

theorem push_chain {c c' : Ctx} (h : c.chain = c'.chain) (s : ScopeId) :
    (c.push s).chain = (c'.push s).chain := by simp [Ctx.push, h]

theorem enter_chain {c c' : Ctx} (h : c.chain = c'.chain) (s : ScopeId) (a e : Bool) :
    (c.enter s a e).chain = (c'.enter s a e).chain := by simp [Ctx.enter, h]

theorem enterFn_chain {c c' : Ctx} (h : c.chain = c'.chain) (sp : Span) (a : Bool) :
    (c.enterFn sp a).chain = (c'.enterFn sp a).chain := by simp [Ctx.enterFn, h]

theorem runeArg_chain {c c' : Ctx} (h : c.chain = c'.chain) (b : Bool) (e : Es) :
    (if b then c.tracked e else c).chain = (if b then c'.tracked e else c').chain := by
  cases b <;> simp [Ctx.tracked, h]

theorem label_chain {c c' : Ctx} (h : c.chain = c'.chain) (d : Bool) (sp : Span) :
    (c.label d sp).chain = (c'.label d sp).chain := by
  unfold Ctx.label; rw [h]; split <;> simp [Ctx.push, h]

theorem pushIf_chain {c c' : Ctx} (h : c.chain = c'.chain) (b : Bool) (s : ScopeId) :
    (if b = true then c.push s else c).chain = (if b = true then c'.push s else c').chain := by
  cases b <;> simp [Ctx.push, h]

mutual

/-- **Every site of `sw` is a reference of `walk`** (sec-identifier-resolution): for a node read
    by `sw` in mode `sm` and by `walk` in a mode `wm` that is a binding pattern exactly when `sm`
    is, in contexts with the same scope chain, every site that `sw` records has a reference of
    `walk` with the same name, span and scope chain. -/
theorem sw_walk : ∀ (e : Es) (sm : SMode) (st : List RefStep) (par : SParent) (c : Ctx)
    (wm : Mode) (c' : Ctx), sm.isDecl = wm.isDecl → c.chain = c'.chain →
    ∀ r ∈ sw sm st par c e, SimRef r (walk wm c' e)
  | .ident n sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp_all [sw, walk, Mode.isDecl, SMode.isDecl] <;> subst hr <;>
      exact simRef_ref hc
  | .leaf _ _, sm, _, _, _, _, _, _, _ => by cases sm <;> simp [sw]
  | .lit _ _, sm, _, _, _, _, _, _, _ => by cases sm <;> simp [sw]
  | .node t ks _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      exact swList_sim ks _ _ c .expr c' rfl hc r hr
  | .call f args o _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact (sw_walk f .expr _ par c .expr c' rfl hc r hr).left _
        · exact (swList_sim args .expr .argument _ .expr _ rfl
            (runeArg_chain hc (isTrackedRuneCallee f) f) r hr).right _
  | .new f args _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact ((sw_walk f .expr [] .other c .expr c' rfl hc r hr).right _).left _
        · exact (swList_sim args .expr .other c .expr c' rfl hc r hr).right _
  | .member o p _ _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact (sw_walk o .expr _ par c _ c' rfl hc r hr).left _
        · exact (swList_sim p .expr .other c .expr c' rfl hc r hr).right _
  | .assign op t v _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · refine SimRef.left _ ?_
          split
          · exact sw_walk t .assign [] .other c _ c' rfl hc r hr
          · exact sw_walk t .assign [] .other c _ c' rfl hc r hr
        · exact (sw_walk v .expr [] _ c .expr c' rfl hc r hr).right _
  | .update t _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | exact sw_walk t .assign [] .other c _ c' rfl hc r hr
  | .await a _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | exact (sw_walk a .expr [] .other c .expr c' rfl hc r hr).right _
  | .func k name params body eb sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    have h1 := pushIf_chain hc (k == .expression && !name.isEmpty) ⟨sp, .fnName⟩
    have hp := push_chain (enterFn_chain h1 sp (k == .arrow)) ⟨sp, .fnParams⟩
    have hb := enter_chain hp ⟨sp, .fnBody⟩ (k == .arrow) eb
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact ((swList_sim params .decl .other _ (.decl .parameter []) _ rfl hp r hr).right _).left _
        · refine SimRef.right _ ?_
          split at hr
          · exact swList_sim body .expr .other _ .expr _ rfl hb r hr
          · exact swStmts_sim body _ true _ _ hb r hr
  | .cls decl name sup members sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    have hb := push_chain (pushIf_chain hc (!decl && !name.isEmpty) ⟨sp, .classScope⟩) ⟨sp, .classBody⟩
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact ((swList_sim sup .expr .other _ .expr _ rfl hb r hr).right _).left _
        · exact (swList_sim members .expr .other _ .expr _ rfl hb r hr).right _
  | .field _ _ ke v _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact (swList_sim ke .expr .other c .expr c' rfl hc r hr).left _
        · exact (swList_sim v .expr _ c .expr c' rfl hc r hr).right _
  | .method kind _ _ ke f _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact (swList_sim ke .expr .other c .expr c' rfl hc r hr).left _
        · exact (sw_walk f .expr [] _ c .expr c' rfl hc r hr).right _
  | .staticBlock body sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | exact swStmts_sim body false false _ _ (enter_chain hc ⟨sp, .staticBlock⟩ false false) r hr
  | .objectPat ps _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl, Mode.base, SMode.pat] at hr hm ⊢ <;>
      first
      | (simp at hm; done)
      | exact swList_sim ps _ _ c _ c' rfl hc r hr
  | .arrayPat es _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl, Mode.base, SMode.pat] at hr hm ⊢ <;>
      first
      | (simp at hm; done)
      | exact swList_sim es _ _ c _ c' rfl hc r hr
  | .property ke v _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    rcases List.mem_append.mp (by simpa only [sw] using hr) with hr | hr
    · exact (swList_sim ke .expr .other c .expr c' rfl hc r hr).left _
    · refine SimRef.right _ (sw_walk v sm [] _ c wm.base c' ?_ hc r hr)
      cases sm <;> cases wm <;> simp_all [Mode.isDecl, SMode.isDecl, Mode.base]
  | .defaultVal t v _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    rcases List.mem_append.mp (by simpa only [sw] using hr) with hr | hr
    · cases wm with
      | decl f i =>
        simp only [walk]
        exact (sw_walk t sm [] .other c _ { c' with bindable := isBindableCall v } hm
          (by simpa using hc) r hr).left _
      | _ =>
        simp only [walk]
        exact (sw_walk t sm [] .other c _ c' (by simpa [Mode.isDecl, SMode.isDecl, Mode.base] using hm) hc r hr).left _
    · cases wm with
      | decl f i =>
        simp only [walk]
        exact (sw_walk v .expr [] _ c .expr { c' with propsDefault := c'.propsDefault || isPropsInit i }
          rfl (by simpa using hc) r hr).right _
      | _ =>
        simp only [walk]
        exact (sw_walk v .expr [] _ c .expr c' rfl hc r hr).right _
  | .rest a _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    refine sw_walk a sm [] .other c wm.base c' ?_ hc r (by simpa only [sw] using hr)
    cases sm <;> cases wm <;> simp_all [Mode.isDecl, SMode.isDecl, Mode.base]
  | .varDecl k ds _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | exact swDecls_sim ds k false c c' hc r hr
  | .declarator t i _, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact (sw_walk t .decl [] _ c _ c' rfl hc r hr).left _
        · exact (swList_sim i .expr _ c .expr c' rfl hc r hr).right _
  | .block body sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | exact swList_sim body .expr .other _ .expr _ rfl (push_chain hc ⟨sp, .block⟩) r hr
  | .forStmt head body sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    have hs := push_chain hc ⟨sp, .forScope⟩
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact (swList_sim head .expr .other _ .expr _ rfl hs r hr).left _
        · exact (sw_walk body .expr [] .other _ .expr _ rfl hs r hr).right _
  | .forInOf aw l rt body sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    have hs := push_chain hc ⟨sp, .forScope⟩
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact ((((sw_walk l .assign [] .other _ (.assign .assign true false) _ rfl hs r
              hr).right _).left _).left _)
          · exact (((sw_walk rt .expr [] .other _ .expr _ rfl hs r hr).right _).left _)
        · exact (sw_walk body .expr [] .other _ .expr _ rfl hs r hr).right _
  | .catchClause ps body sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    have hs := push_chain hc ⟨sp, .catchScope⟩
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact (swList_sim ps .decl .other _ (.decl .catchParameter []) _ rfl hs r hr).left _
        · exact (swList_sim body .expr .other _ .expr _ rfl hs r hr).right _
  | .switchStmt d cs sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | rcases List.mem_append.mp hr with hr | hr
        · exact (sw_walk d .expr [] .other c .expr c' rfl hc r hr).left _
        · exact (swList_sim cs .expr .other _ .expr _ rfl (push_chain hc ⟨sp, .switchScope⟩) r
            hr).right _
  | .labeled dollar body sp, sm, st, par, c, wm, c', hm, hc => by
    intro r hr
    cases sm <;> cases wm <;> simp only [sw, walk, Mode.isDecl, SMode.isDecl] at hr hm ⊢ <;>
      first
      | (simp at hr; done)
      | (simp at hm; done)
      | exact (sw_walk body .expr [] .other _ .expr _ rfl (label_chain hc dollar sp) r hr).right _
  | .importDecl .., sm, _, _, _, _, _, _, _ => by simp [sw]
  | .exportNamed .., sm, _, _, _, _, _, _, _ => by simp [sw]

/-- `sw_walk` for the nodes of a list. -/
theorem swList_sim : ∀ (es : List Es) (sm : SMode) (par : SParent) (c : Ctx) (wm : Mode)
    (c' : Ctx), sm.isDecl = wm.isDecl → c.chain = c'.chain →
    ∀ r ∈ swList sm par c es, SimRef r (walkList wm c' es)
  | [], _, _, _, _, _, _, _ => by simp [swList]
  | e :: es, sm, par, c, wm, c', hm, hc => by
    intro r hr
    simp only [swList, walkList] at hr ⊢
    rcases List.mem_append.mp hr with hr | hr
    · exact (sw_walk e sm [] par c wm c' hm hc r hr).left _
    · exact (swList_sim es sm par c wm c' hm hc r hr).right _

/-- `sw_walk` for the statements of a function body or class static block. -/
theorem swStmts_sim : ∀ (es : List Es) (ctor first : Bool) (c c' : Ctx), c.chain = c'.chain →
    ∀ r ∈ swStmts ctor first c es, SimRef r (walkList .expr c' es)
  | [], _, _, _, _, _ => by simp [swStmts]
  | e :: es, ctor, first, c, c', hc => by
    intro r hr
    simp only [swStmts, walkList] at hr ⊢
    rcases List.mem_append.mp hr with hr | hr
    · exact (sw_walk e .expr [] _ c .expr c' rfl hc r hr).left _
    · exact (swStmts_sim es ctor false c c' hc r hr).right _

/-- `sw_walk` for the declarators of a variable declaration. -/
theorem swDecls_sim : ∀ (ds : List Es) (k : VarKind) (top : Bool) (c c' : Ctx),
    c.chain = c'.chain → ∀ r ∈ swDecls k top c ds, SimRef r (walkDecls k c' ds)
  | [], _, _, _, _, _ => by simp [swDecls]
  | e :: ds, k, top, c, c', hc => by
    intro r hr
    cases e with
    | declarator t i _ =>
      simp only [swDecls, walkDecls] at hr ⊢
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact ((sw_walk t .decl [] _ c _ c' rfl hc r hr).left _).left _
        · exact ((swList_sim i .expr _ c .expr c' rfl hc r hr).right _).left _
      · exact (swDecls_sim ds k top c c' hc r hr).right _
    | _ =>
      simp only [swDecls, walkDecls] at hr ⊢
      rcases List.mem_append.mp hr with hr | hr
      · exact (sw_walk _ .expr [] .other c .expr c' rfl hc r hr).left _
      · exact (swDecls_sim ds k top c c' hc r hr).right _

end

/-- **Every site of the runes of a module is a reference of the scope analysis**
    (sec-identifier-resolution, sec-scope-tree item 4): for every site `r` that `sw` records in a
    module, the analysis `analyze` of the module has a reference with the name, the span and the
    scope chain of `r`. -/
theorem siteRefs_walk (roots : List Es) :
    ∀ r ∈ siteRefs roots, SimRef r (analyze roots) := by
  unfold analyze
  induction roots with
  | nil => simp [siteRefs]
  | cons e es ih =>
    intro r hr
    simp only [siteRefs, walkList] at hr ⊢
    rcases List.mem_append.mp hr with hr | hr
    · refine SimRef.left _ ?_
      cases e with
      | varDecl k ds sp =>
        simp only [walk]
        exact swDecls_sim ds k true _ _ rfl r hr
      | _ => exact sw_walk _ .expr [] .other _ .expr _ rfl rfl r hr
    · exact (ih r hr).right _

/-- **Rune references are the free references of the scope analysis** (sec-rune-references,
    state.rune.shadowed): a site of the module is a rune reference (`isModRuneRef`) exactly when
    its name is a base rune name and a reference of `analyze` with its name, span and scope chain
    resolves to no declaration of `analyze`. The scope chain that `moduleRuneDiags` resolves in is
    the one of the existing scope analysis. -/
theorem isModRuneRef_walk (roots : List Es) (r : SiteRef) (hr : r ∈ siteRefs roots) :
    ∃ x ∈ refs (analyze roots), x.name = r.name ∧ x.sp = r.sp ∧
      (isModRuneRef (decls (analyze roots)) r = true ↔
        (Rune.baseNames.contains x.name = true ∧
          resolveIn (decls (analyze roots)) x.ctx.chain x.name = none)) := by
  obtain ⟨x, hx, hn, hs, hc⟩ := siteRefs_walk roots r hr
  refine ⟨x, hx, hn, hs, ?_⟩
  simp [isModRuneRef, hn, hc, Option.isNone_iff_eq_none]

/-- **Every diagnostic of the runes of a module is at a free reference of the scope analysis**
    (sec-runes-early-errors, sec-rune-references, state.rune.shadowed): for every diagnostic `d`
    of `moduleRuneDiags`, the analysis `analyze` of the module has a reference with a base rune
    name, at the span of `d`, that resolves to no declaration of the module. -/
theorem moduleRuneDiags_walk (roots : List Es) (d : Diagnostic) (hd : d ∈ moduleRuneDiags roots) :
    ∃ x ∈ refs (analyze roots), x.sp = d.span ∧ Rune.baseNames.contains x.name = true ∧
      resolveIn (decls (analyze roots)) x.ctx.chain x.name = none := by
  obtain ⟨r, hr, hb, hres, hdr⟩ := moduleRuneDiags_sound roots d hd
  obtain ⟨x, hx, hn, hs, hc⟩ := siteRefs_walk roots r hr
  refine ⟨x, hx, ?_, by rw [hn]; exact hb, by rw [hn, hc]; exact hres⟩
  rw [hs]
  obtain ⟨cd, -, rfl⟩ := List.mem_map.mp hdr
  rfl

end Es

end SvelteStatic
