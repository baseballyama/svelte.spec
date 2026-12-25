/-
  Annex D.12 (SvelteElements), package "19-custom-elements-02": the type `"Boolean"` of a listed prop
  without `type` (ce.compile.boolean-inference, PropsDefinition step 2.c), on the syntax trees of the
  scripts, and the attribute values of such a prop.
-/
import SvelteElements.Pkg19CustomElements02
import SvelteElements.Pkg19CustomElements03Settle

namespace SvelteElements.Pkg19CustomElements02

open SvelteCore SvelteStatic SvelteStatic.Es SvelteElements.CE SvelteElements.Pkg19CustomElements01
open SvelteElements.CE.Ext (DefinedLaws)
open SvelteElements.Pkg19CustomElements03 (PComp PHost changeAttr AttrOf Passed HasProp propNameL settleP connectP)

/-! ## The last declaration of a name -/

theorem lastOf_some {α : Type} {p : α → Bool} {l : List α} {a : α} :
    lastOf p l = some a ↔ ∃ pre post, l = pre ++ a :: post ∧ p a = true ∧ ∀ b ∈ post, p b = false := by
  unfold lastOf
  constructor
  · intro h
    induction l with
    | nil => cases h
    | cons x xs ih =>
      by_cases hx : (xs.filter p) = []
      · have hxs : ∀ b ∈ xs, p b = false := by simpa [List.filter_eq_nil_iff] using hx
        rw [List.filter_cons] at h
        split at h
        · rename_i hp
          rw [hx] at h; cases h
          exact ⟨[], xs, rfl, hp, hxs⟩
        · rw [hx] at h; cases h
      · have : ((x :: xs).filter p).getLast? = (xs.filter p).getLast? := by
          rw [List.filter_cons]
          split
          · cases h' : xs.filter p with
            | nil => exact absurd h' hx
            | cons => simp [List.getLast?_cons_cons]
          · rfl
        rw [this] at h
        obtain ⟨pre, post, h1, h2, h3⟩ := ih h
        exact ⟨x :: pre, post, by rw [h1]; rfl, h2, h3⟩
  · rintro ⟨pre, post, rfl, h, hp⟩
    have : post.filter p = [] := by simpa [List.filter_eq_nil_iff] using hp
    rw [List.filter_append, List.filter_cons, this]
    simp [h]

theorem lastOf_none {α : Type} {p : α → Bool} {l : List α} :
    lastOf p l = none ↔ ∀ a ∈ l, p a = false := by
  unfold lastOf
  rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  simp

/-- `d` is the declaration of the name `n` in the top-level scope of a script that counts: the last
    one, imports excluded (more than one is possible for `var` only, scope.duplicate). -/
def LastDecl (roots : List Es) (n : String) (d : Decl) : Prop :=
  ∃ pre post, topDecls roots = pre ++ d :: post ∧ d.name = n ∧ ownDecl d = true ∧
    ∀ e ∈ post, e.name = n → ownDecl e = false

/-- The top-level scope of a script has no declaration of `n` other than an import. -/
def NoDecl (roots : List Es) (n : String) : Prop :=
  ∀ d ∈ topDecls roots, d.name = n → ownDecl d = false

theorem lastOf_lastDecl {roots : List Es} {n : String} {d : Decl} :
    lastOf (fun d => d.name == n && ownDecl d) (topDecls roots) = some d ↔ LastDecl roots n d := by
  rw [lastOf_some]
  unfold LastDecl
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, Bool.and_eq_false_imp]

theorem lastOf_noDecl {roots : List Es} {n : String} :
    lastOf (fun d => d.name == n && ownDecl d) (topDecls roots) = none ↔ NoDecl roots n := by
  rw [lastOf_none]
  unfold NoDecl
  simp only [Bool.and_eq_false_imp, beq_iff_eq]

theorem lastDecl_noDecl {roots : List Es} {n : String} {d : Decl} (h : LastDecl roots n d) :
    ¬NoDecl roots n := by
  obtain ⟨pre, post, h1, h2, h3, _⟩ := h
  intro hn
  rw [hn d (by rw [h1]; simp) h2] at h3; cases h3

theorem lastDecl_unique {roots : List Es} {n : String} {d d' : Decl} (h : LastDecl roots n d)
    (h' : LastDecl roots n d') : d = d' :=
  Option.some.inj ((lastOf_lastDecl.mpr h).symm.trans (lastOf_lastDecl.mpr h'))

/-! ## ce.compile.boolean-inference: when the type is inferred -/

/-- The value is a Boolean literal, `true` or `false`. -/
def BoolLit (o : Option Es) : Prop := ∃ b sp, o = some (.lit (.boolean b) sp)

theorem boolLit_iff (o : Option Es) : o.any isBoolLit = true ↔ BoolLit o := by
  cases o with
  | none => simp [BoolLit]
  | some e =>
    unfold isBoolLit BoolLit
    simp only [Option.any_some, Option.some.injEq]
    split
    · simp
    · rename_i h
      refine iff_of_false (by simp) ?_
      rintro ⟨b, sp, he⟩; exact h b sp he

/-- "A binding with that name in the top-level scope of the instance script has a Boolean literal as
    initial value" (ce.compile.boolean-inference): the instance script declares `n` with such an
    initial value, or it does not declare `n`, no snippet block at the top level of the template has the
    name, and the module script declares `n` with a Boolean literal as initializer. -/
def BoolInitial (runes : Bool) (inst mods : List Es) (snippets : List String) (n : String) : Prop :=
  (∃ d, LastDecl inst n d ∧ BoolLit (initialOf runes inst d)) ∨
    (NoDecl inst n ∧ n ∉ snippets ∧ ∃ d, LastDecl mods n d ∧ BoolLit d.init.head?)

/-- `boolBinding`, which the executable runs, decides `BoolInitial`. -/
theorem boolBinding_iff (runes : Bool) (inst mods : List Es) (snippets : List String) (n : String) :
    boolBinding runes inst mods snippets n = true ↔ BoolInitial runes inst mods snippets n := by
  unfold boolBinding topBinding BoolInitial
  cases h : lastOf (fun d => d.name == n && ownDecl d) (topDecls inst) with
  | some d =>
    have hd := lastOf_lastDecl.mp h
    simp only [Option.any_some, boolLit_iff]
    constructor
    · intro hb; exact .inl ⟨d, hd, hb⟩
    · rintro (⟨d', hd', hb⟩ | ⟨hn, _⟩)
      · rw [lastDecl_unique hd hd']; exact hb
      · exact absurd hn (lastDecl_noDecl hd)
  | none =>
    have hn := lastOf_noDecl.mp h
    dsimp only
    by_cases hs : n ∈ snippets
    · simp only [List.contains_iff_mem, hs, ↓reduceIte]
      refine iff_of_false (by simp) ?_
      rintro (⟨d', hd', _⟩ | ⟨_, h', _⟩)
      · exact lastDecl_noDecl hd' hn
      · exact h' trivial
    · simp only [List.contains_iff_mem, hs, ↓reduceIte]
      cases hm : lastOf (fun d => d.name == n && ownDecl d) (topDecls mods) with
      | none =>
        refine iff_of_false (by simp) ?_
        rintro (⟨d', hd', _⟩ | ⟨_, _, d', hd', _⟩)
        · exact lastDecl_noDecl hd' hn
        · exact lastDecl_noDecl hd' (lastOf_noDecl.mp hm)
      | some d =>
        simp only [Option.map_some, Option.any_some, boolLit_iff]
        constructor
        · intro hb; exact .inr ⟨hn, not_false, d, lastOf_lastDecl.mp hm, hb⟩
        · rintro (⟨d', hd', _⟩ | ⟨_, _, d', hd', hb⟩)
          · exact absurd hn (lastDecl_noDecl hd')
          · rw [lastDecl_unique (lastOf_lastDecl.mp hm) hd']; exact hb

theorem setConfig_find (l : List ConfigProp) (p : ConfigProp) (n : String) :
    (setConfig l p).find? (·.name == n) =
      if p.name == n then some p else l.find? (·.name == n) := by
  unfold setConfig
  split
  · rename_i h
    induction l with
    | nil => cases h
    | cons q l ih =>
      rw [List.map_cons, List.find?_cons, List.find?_cons]
      by_cases hq : q.name = p.name
      · simp only [hq, beq_self_eq_true, ↓reduceIte]
        cases hn : p.name == n
        · simp only [Bool.false_eq_true, ↓reduceIte]
          clear ih h
          induction l with
          | nil => rfl
          | cons r l ih =>
            rw [List.map_cons, List.find?_cons, List.find?_cons]
            by_cases hr : r.name = p.name
            · simp only [hr, beq_self_eq_true, ↓reduceIte, hn]; exact ih
            · simp only [beq_eq_false_iff_ne.mpr hr, Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [↓reduceIte]
      · have h' : l.any (·.name == p.name) = true := by
          simpa [hq] using h
        have ih := ih h'
        simp only [beq_eq_false_iff_ne.mpr hq, Bool.false_eq_true, ↓reduceIte, ih]
        cases hn : q.name == n
        · rfl
        · have : (p.name == n) = false := by
            rw [beq_eq_false_iff_ne]; intro hp
            exact hq ((beq_iff_eq.mp hn).trans hp.symm)
          simp [this]
  · rename_i h
    rw [List.find?_append]
    cases hn : p.name == n
    · simp [hn]
    · have : l.find? (·.name == n) = none := by
        rw [List.find?_eq_none]
        intro q hq hqn
        refine h (List.any_eq_true.mpr ⟨q, hq, ?_⟩)
        rw [beq_iff_eq] at *; exact hqn.trans hn.symm
      simp [this, hn]

/-- The entry of a name in the `props` configuration of an object literal is the last property with
    that key: the one whose `type`, or its absence, counts for ce.compile.boolean-inference. -/
theorem configProps_find (y : XCtx) (ps qs : List JsProperty) (p : JsProperty)
    (hp : XCtx.propNamed ps "props" = some p) (hs : y.propValueShape p = .object qs) (n : String) :
    (configProps y ps).find? (·.name == n) =
      lastOf (·.name == n) (qs.filterMap (configProp y)) := by
  have key : ∀ l acc : List ConfigProp, (l.foldl setConfig acc).find? (·.name == n) =
      (lastOf (·.name == n) l).or (acc.find? (·.name == n)) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons q l ih =>
      intro acc
      rw [List.foldl_cons, ih, setConfig_find]
      unfold lastOf
      rw [List.filter_cons]
      cases hq : q.name == n
      · simp
      · simp only [↓reduceIte]
        cases l.filter (·.name == n) with
        | nil => rfl
        | cons r rs => simp [List.getLast?_cons]
  unfold configProps
  simp only [hp, Option.map_some, hs]
  rw [key]; simp

/-- The record of a name that the configuration lists has the listed type, and without one the type
    that the binding gives. -/
theorem defOf_listed (config : List ConfigProp) (declared : List String) (bools : String → Bool)
    (n : String) (p : ConfigProp) (hp : config.find? (·.name == n) = some p) :
    defOf (propsDefinition config declared bools) n =
      some { name := n, attr := p.attr, reflect := p.reflect,
             type := match p.type with
               | some t => some t
               | none => if bools n then some .boolean else none } := by
  have hn : p.name = n := by simpa using List.find?_some hp
  rw [Pkg19CustomElements03.propsDefinition_eq]
  unfold defOf
  rw [List.find?_append, List.find?_map]
  have : config.find? ((fun d : PropDef => d.name == n) ∘ Pkg19CustomElements03.recordOf bools) =
      some p := hp
  rw [this]
  subst hn; rfl

/-- **ce.compile.boolean-inference**, for the client module of every component: a name `n` that the
    `props` configuration lists without a `type` has the type `"Boolean"` if and only if a binding `n` of
    the top-level scope of the instance script has a Boolean literal as initial value; otherwise it has
    no type. Whether `n` is a declared prop does not matter. A listed `type` stays (last part). -/
theorem type_inferred {W : Type} (y : XCtx) (gs : List PlacedGroup) (id : String) (hmr : Bool)
    (fallback : String → Option W) (cfg : Config Js) (n : String) (p : ConfigProp)
    (hp : cfg.props.find? (·.name == n) = some p) :
    let R := defOf ((modOf y gs id hmr fallback).comp cfg).defs n
    let B := BoolInitial y.x.runes (scriptRoots gs .instanceScript) (scriptRoots gs .moduleScript)
      (snippetNames y.x.c) n
    (p.type = none → (R.bind (·.type) = some .boolean ↔ B) ∧ (R.bind (·.type) = none ↔ ¬B)) ∧
      (∀ t, p.type = some t → R.bind (·.type) = some t) := by
  dsimp only
  have h := defOf_listed cfg.props (modOf y gs id hmr fallback).declared
    (modOf y gs id hmr fallback).boolBinding n p hp
  have hb := boolBinding_iff y.x.runes (scriptRoots gs .instanceScript) (scriptRoots gs .moduleScript)
    (snippetNames y.x.c) n
  have hR : defOf ((modOf y gs id hmr fallback).comp cfg).defs n = _ := h
  rw [hR, ← hb]
  have hm : (modOf y gs id hmr fallback).boolBinding n = boolBinding y.x.runes
      (scriptRoots gs .instanceScript) (scriptRoots gs .moduleScript) (snippetNames y.x.c) n := rfl
  rw [hm]
  refine ⟨fun ht => ?_, fun t ht => ?_⟩
  · simp only [ht, Option.bind_some]
    cases boolBinding y.x.runes _ _ _ n <;> simp
  · simp only [ht, Option.bind_some]

/-! ## The declarations of a script, on its syntax tree -/

/-- `Binds t n v`: the target `t` of a declarator binds `n` (sec-scopes, ECMA-262 BoundNames), directly
    or as a property of an object pattern; `v` is the default value of the property, if any. -/
inductive Binds : Es → String → Option Es → Prop
  | ident (n : String) (sp : Span) : Binds (.ident n sp) n none
  | prop {ps : List Es} {ke : List Es} {n : String} {isp sp osp : Span} :
      Es.property ke (.ident n isp) sp ∈ ps → Binds (.objectPat ps osp) n none
  | default {ps : List Es} {ke : List Es} {n : String} {v : Es} {isp dsp sp osp : Span} :
      Es.property ke (.defaultVal (.ident n isp) v dsp) sp ∈ ps → Binds (.objectPat ps osp) n (some v)

/-- `Declares roots n init v`: a variable declaration at the top level of the script, of any kind,
    exported or not (the trees have the declaration of an `export` statement in place of the
    statement), has a declarator with the initializer `init` whose target binds `n`, with the default
    value `v` in the pattern. The other declarators and statements are arbitrary. -/
def Declares (roots : List Es) (n : String) (init : List Es) (v : Option Es) : Prop :=
  ∃ k ds sp t dsp, Es.varDecl k ds sp ∈ roots ∧ Es.declarator t init dsp ∈ ds ∧ Binds t n v

/-- The name `n` is declared once in the top-level scope of a script, not by an import. Every accepted
    component satisfies it for each name that a `let`, `const`, function or class declares
    (scope.duplicate). -/
def Once (roots : List Es) (n : String) : Prop :=
  ∃ d, (topDecls roots).filter (·.name == n) = [d] ∧ ownDecl d = true

theorem mem_walkList {m : Es.Mode} {c : Es.Ctx} {it : Es.Item} {e : Es} {l : List Es} (he : e ∈ l)
    (h : it ∈ walk m c e) : it ∈ walkList m c l := by
  induction l with
  | nil => cases he
  | cons x xs ih =>
    rw [walkList, List.mem_append]
    rcases List.mem_cons.mp he with rfl | he
    · exact .inl h
    · exact .inr (ih he)

theorem mem_walkDecls {k : VarKind} {c : Es.Ctx} {it : Es.Item} {t : Es} {i : List Es} {sp : Span}
    {ds : List Es} (hd : Es.declarator t i sp ∈ ds) (h : it ∈ walk (.decl (Es.varForm k) i) c t) :
    it ∈ walkDecls k c ds := by
  induction ds with
  | nil => cases hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [walkDecls]; simp [h]
    · have ih' := ih hd
      clear hd
      cases x with
      | declarator => rw [walkDecls]; exact List.mem_append_right _ ih'
      | _ => rw [walkDecls]; exact List.mem_append_right _ ih'; simp

/-- What `Binds` binds is a declaration of the scope analysis, in the context of the declarator. -/
theorem binds_walk {t : Es} {n : String} {v : Option Es} (h : Binds t n v) (f : DeclForm)
    (i : List Es) (c : Es.Ctx) :
    ∃ sp c', c'.chain = c.chain ∧ Es.Item.decl n sp f c' i ∈ walk (.decl f i) c t := by
  cases h with
  | ident n sp => exact ⟨sp, c, rfl, by simp [walk]⟩
  | @prop _ _ _ isp _ _ h =>
    refine ⟨isp, c, rfl, ?_⟩
    rw [walk]; dsimp only [Es.Mode.base]
    refine mem_walkList h ?_
    rw [walk]; dsimp only [Es.Mode.base]
    rw [List.mem_append]; right
    rw [walk]; exact List.mem_singleton.mpr rfl
  | @default _ _ _ v isp _ _ _ h =>
    refine ⟨isp, { c with bindable := isBindableCall v }, rfl, ?_⟩
    rw [walk]; dsimp only [Es.Mode.base]
    refine mem_walkList h ?_
    rw [walk]; dsimp only [Es.Mode.base]
    rw [List.mem_append]; right
    rw [walk]
    rw [List.mem_append]; left
    rw [walk]; exact List.mem_singleton.mpr rfl

theorem topScope (f : DeclForm) (c : Es.Ctx) (h : c.chain = [outerScope]) :
    declScopeOf f c = outerScope := by
  unfold declScopeOf varScope headScope
  rw [h]; cases f <;> rfl

/-- A declarator at the top level of a script declares in its top-level scope. -/
theorem declares_topDecls {roots : List Es} {n : String} {init : List Es} {v : Option Es}
    (h : Declares roots n init v) : ∃ d ∈ topDecls roots, d.name = n ∧ d.init = init ∧
      ownDecl d = true := by
  obtain ⟨k, ds, sp, t, dsp, h1, h2, h3⟩ := h
  obtain ⟨isp, c', hc, h4⟩ := binds_walk h3 (Es.varForm k) init Es.Ctx.root
  refine ⟨⟨n, isp, Es.varForm k, c', init⟩, ?_, rfl, rfl, by cases k <;> rfl⟩
  unfold topDecls frameOf decls analyze
  rw [List.mem_filter, List.mem_filterMap]
  refine ⟨⟨_, mem_walkList h1 (by rw [walk]; exact mem_walkDecls h2 h4; intro _ _ h; cases h), rfl⟩, ?_⟩
  exact decide_eq_true (topScope _ _ hc)

/-- When the name is declared once, that declarator is the declaration that counts. -/
theorem declares_lastDecl {roots : List Es} {n : String} {init : List Es} {v : Option Es}
    (h : Declares roots n init v) (ho : Once roots n) : ∃ d, LastDecl roots n d ∧ d.init = init := by
  obtain ⟨d, hd, hn, hi, hown⟩ := declares_topDecls h
  obtain ⟨d', hf, _⟩ := ho
  have hd' : d ∈ (topDecls roots).filter (·.name == n) := List.mem_filter.mpr ⟨hd, by simp [hn]⟩
  rw [hf, List.mem_singleton] at hd'
  subst hd'
  refine ⟨d, ?_, hi⟩
  have : lastOf (·.name == n) (topDecls roots) = some d := by unfold lastOf; rw [hf]; rfl
  obtain ⟨pre, post, h1, h2, h3⟩ := lastOf_some.mp this
  refine ⟨pre, post, h1, hn, hown, fun e he hen => ?_⟩
  have := h3 e he
  simp [hen] at this

/-! ### The fallbacks of a `$props()` declaration -/

/-- The names that the items declare in the top-level scope. -/
def topNames (A : List Es.Item) : List String := (frameOf (decls A) outerScope).map (·.name)

theorem topNames_append (a b : List Es.Item) : topNames (a ++ b) = topNames a ++ topNames b := by
  simp [topNames, frameOf, decls, List.filterMap_append, List.filter_append]

theorem pattern_names (f : DeclForm) (i : List Es) :
    ∀ ps : List Es, ((ps.filterMap propFallback).map (·.1)).Sublist
      (topNames (walkList (.decl f i) Es.Ctx.root ps))
  | [] => List.nil_sublist _
  | p :: ps => by
    have ih := pattern_names f i ps
    rw [walkList, topNames_append, List.filterMap_cons]
    have one : ∀ {n : String} {sp : Span} {c : Es.Ctx}, c.chain = [outerScope] →
        topNames [Es.Item.decl n sp f c i] = [n] := by
      intro n sp c hc
      unfold topNames decls frameOf
      simp [Decl.scope, topScope f c hc]
    cases hp : propFallback p with
    | none => exact ih.trans (List.sublist_append_right _ _)
    | some nv =>
      show ([nv.1] ++ (ps.filterMap propFallback).map (·.1)).Sublist _
      refine List.Sublist.append ?_ ih
      unfold propFallback at hp
      split at hp
      · cases hp
        rw [walk, topNames_append]; dsimp only [Es.Mode.base]
        rw [walk]
        rw [one rfl]; exact List.sublist_append_right _ _
      · cases hp
        rw [walk, topNames_append]; dsimp only [Es.Mode.base]
        rw [walk]
        rw [topNames_append, walk]
        rw [one rfl]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      · cases hp
        rw [walk]; dsimp only [Es.Mode.base]
        rw [walk]
        rw [one rfl]; exact List.Sublist.refl _
      · cases hp

theorem declarators_names (k : VarKind) : ∀ ds : List Es,
    ((ds.flatMap declFallbacks).map (·.1)).Sublist (topNames (walkDecls k Es.Ctx.root ds))
  | [] => List.nil_sublist _
  | d :: ds => by
    have ih := declarators_names k ds
    rw [List.flatMap_cons, List.map_append]
    cases d with
    | declarator t i sp =>
      rw [walkDecls, topNames_append, topNames_append]
      refine List.Sublist.append ?_ ih
      refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      unfold declFallbacks
      split
      · rename_i ps _ i' _ heq
        cases heq
        split
        · rw [walk]; dsimp only [Es.Mode.base]
          exact pattern_names _ _ _
        · exact List.nil_sublist _
      · exact List.nil_sublist _
    | _ =>
      rw [walkDecls, topNames_append]
      · exact List.Sublist.append (List.nil_sublist _) ih
      · simp

theorem fallbacks_names : ∀ roots : List Es,
    ((fallbacks roots).map (·.1)).Sublist ((topDecls roots).map (·.name))
  | [] => List.nil_sublist _
  | e :: es => by
    have ih := fallbacks_names es
    have h : (topDecls (e :: es)).map (·.name) =
        topNames (walk .expr Es.Ctx.root e) ++ (topDecls es).map (·.name) := by
      show topNames (walkList .expr Es.Ctx.root (e :: es)) = _
      rw [walkList, topNames_append]; rfl
    rw [h]
    unfold fallbacks
    rw [List.flatMap_cons, List.map_append]
    refine List.Sublist.append ?_ ih
    split
    · rw [walk]; exact declarators_names _ _; intro _ _ h; cases h
    · exact List.nil_sublist _

/-- The fallback of a prop whose local name is declared once is the one written in the pattern. -/
theorem fallback_eq {roots : List Es} {n : String} {init : List Es} {v : Es}
    (h : Declares roots n init (some v)) (hi : isPropsInit init = true) (ho : Once roots n) :
    (lastOf (·.1 == n) (fallbacks roots)).bind (·.2) = unbindable v := by
  obtain ⟨k, ds, sp, t, dsp, h1, h2, h3⟩ := h
  have hmem : (n, unbindable v) ∈ fallbacks roots := by
    unfold fallbacks
    refine List.mem_flatMap.mpr ⟨_, h1, List.mem_flatMap.mpr ⟨_, h2, ?_⟩⟩
    cases h3 with
    | default hp =>
      unfold declFallbacks
      simp only [hi, ↓reduceIte]
      exact List.mem_filterMap.mpr ⟨_, hp, rfl⟩
  have hlen : ((fallbacks roots).filter (·.1 == n)).length ≤ 1 := by
    obtain ⟨d, hf, _⟩ := ho
    have hs := (fallbacks_names roots).filter (· == n)
    rw [List.filter_map, List.filter_map] at hs
    have := hs.length_le
    simp only [List.length_map] at this
    have e : ((topDecls roots).filter ((· == n) ∘ (·.name))) = [d] := hf
    rw [e] at this
    exact this
  have hm : (n, unbindable v) ∈ (fallbacks roots).filter (·.1 == n) :=
    List.mem_filter.mpr ⟨hmem, by simp⟩
  unfold lastOf
  generalize (fallbacks roots).filter (·.1 == n) = l at hlen hm ⊢
  cases l with
  | nil => cases hm
  | cons x xs =>
    cases xs with
    | nil => cases List.mem_singleton.mp hm; rfl
    | cons => simp only [List.length_cons] at hlen; omega

/-! ## ce.compile.boolean-inference: the four forms -/

variable {inst mods : List Es} {snippets : List String} {n : String}

/-- **A declared prop in runes mode**: `let { ..., key: n = v, ... } = $props()` in the instance script
    gives `n` the type `"Boolean"` if and only if `v` is `true` or `false`, or `$bindable(true)` or
    `$bindable(false)`. -/
theorem fallback_inferred {init : List Es} {v : Es} (h : Declares inst n init (some v))
    (hi : isPropsInit init = true) (ho : Once inst n) :
    BoolInitial true inst mods snippets n ↔
      (∃ b sp, v = .lit (.boolean b) sp) ∨
        ∃ b sp s1 args o s2, v = .call (.ident "$bindable" s1) (.lit (.boolean b) sp :: args) o s2 := by
  obtain ⟨d, hd, hdi⟩ := declares_lastDecl h ho
  have hname : d.name = n := by obtain ⟨_, _, _, h, _⟩ := hd; exact h
  have he : initialOf true inst d = unbindable v := by
    unfold initialOf
    rw [hdi, hi, hname]
    exact fallback_eq h hi ho
  have hb : BoolInitial true inst mods snippets n ↔ BoolLit (unbindable v) := by
    rw [← he]
    constructor
    · rintro (⟨d', hd', hb⟩ | ⟨hn, _⟩)
      · rw [lastDecl_unique hd hd']; exact hb
      · exact absurd hn (lastDecl_noDecl hd)
    · intro hb; exact .inl ⟨d, hd, hb⟩
  rw [hb]
  unfold BoolLit unbindable
  split
  · rename_i s1 args o s2
    constructor
    · rintro ⟨b, sp, hb⟩
      cases args with
      | nil => cases hb
      | cons a as => cases hb; exact .inr ⟨b, sp, _, _, _, _, rfl⟩
    · rintro (⟨b, sp, hb⟩ | ⟨b, sp, _, _, _, _, hb⟩)
      · cases hb
      · cases hb; exact ⟨b, sp, rfl⟩
  · rename_i hne
    constructor
    · rintro ⟨b, sp, hb⟩; exact .inl ⟨b, sp, Option.some.inj hb⟩
    · rintro (⟨b, sp, hb⟩ | ⟨b, sp, s1, args, o, s2, hb⟩)
      · exact ⟨b, sp, by rw [hb]⟩
      · exact absurd hb (hne _ _ _ _)

/-- **Any other variable of the instance script**, in both modes (`runes`): `export let n = e` of a
    legacy component, and a variable that is not a prop, `let n = e`, `const n = e`, `var n = e`. The
    type is `"Boolean"` if and only if the initializer `e` is `true` or `false`; so `$state(false)`,
    `$derived(false)` and `!1` give none. -/
theorem variable_inferred (runes : Bool) {e : Es} {v : Option Es} (h : Declares inst n [e] v)
    (hi : isPropsInit [e] = false) (ho : Once inst n) :
    BoolInitial runes inst mods snippets n ↔ ∃ b sp, e = .lit (.boolean b) sp := by
  obtain ⟨d, hd, hdi⟩ := declares_lastDecl h ho
  have he : initialOf runes inst d = some e := by
    unfold initialOf; rw [hdi, hi, Bool.and_false]; rfl
  constructor
  · rintro (⟨d', hd', b, sp, hb⟩ | ⟨hn, _⟩)
    · rw [← lastDecl_unique hd hd', he] at hb; exact ⟨b, sp, Option.some.inj hb⟩
    · exact absurd hn (lastDecl_noDecl hd)
  · rintro ⟨b, sp, rfl⟩; exact .inl ⟨d, hd, b, sp, he⟩

/-- **A variable of the module script** that the instance script sees: no declaration of the instance
    script and no top-level snippet block has its name. -/
theorem module_inferred (runes : Bool) {e : Es} {v : Option Es} (h : Declares mods n [e] v)
    (ho : Once mods n) (hn : NoDecl inst n) (hs : n ∉ snippets) :
    BoolInitial runes inst mods snippets n ↔ ∃ b sp, e = .lit (.boolean b) sp := by
  obtain ⟨d, hd, hdi⟩ := declares_lastDecl h ho
  constructor
  · rintro (⟨d', hd', _⟩ | ⟨_, _, d', hd', b, sp, hb⟩)
    · exact absurd hn (lastDecl_noDecl hd')
    · rw [← lastDecl_unique hd hd', hdi] at hb; exact ⟨b, sp, Option.some.inj hb⟩
  · rintro ⟨b, sp, rfl⟩; exact .inr ⟨hn, hs, d, hd, b, sp, by rw [hdi]; rfl⟩

/-- **Nothing else**: without a declaration of `n` in the two scripts there is no inference, and a
    declaration of the instance script hides the variable of the module script. -/
theorem not_inferred (runes : Bool) (hn : NoDecl inst n) (hm : NoDecl mods n) :
    ¬BoolInitial runes inst mods snippets n := by
  rintro (⟨d, hd, _⟩ | ⟨_, _, d, hd, _⟩)
  · exact lastDecl_noDecl hd hn
  · exact lastDecl_noDecl hd hm

/-! ## The attribute values of such a prop -/

variable {V : Type}

/-- **ce.compile.boolean-inference**, "the attribute values of that name are then converted to
    Booleans", for a host of the module `m` of the component, in every state `x`: setting or changing
    the attribute of the listed name `n` stores and passes `true`, and removing it passes `false`,
    whatever the value of the attribute. The theorem does not ask that `n` is declared: the props record
    of the instance gets the Boolean also when the component reads `n` only through a rest element. -/
theorem inferred_change {y : XCtx} {gs : List PlacedGroup} {id : String} {hmr : Bool}
    {fallback : String → Option V} {cfg : Config Js} {p : ConfigProp}
    (hp : cfg.props.find? (·.name == n) = some p) (ht : p.type = none)
    (hb : BoolInitial y.x.runes (scriptRoots gs .instanceScript) (scriptRoots gs .moduleScript)
      (snippetNames y.x.c) n)
    (P : PComp V) (hP : P.toComp = (modOf y gs id hmr fallback).comp cfg) (O : Oracle V)
    (x : PHost V) (name : String) (s : Option String) (d : PropDef)
    (hd : AttrOf P.low P.defs (lower name) d) (hdn : d.name = n)
    (hs : s.isSome = true ∨ (getAttr (lower name) x.h.attrs).isSome = true) :
    ∃ x', changeAttr P O x name s = .ok x' ∧ Passed x' n (O.bool s.isSome) := by
  have hty : d.type = some .boolean := by
    have h := ((type_inferred y gs id hmr fallback cfg n p hp).1 ht).1.mpr hb
    have hr := hd.record
    rw [hdn, show P.defs = ((modOf y gs id hmr fallback).comp cfg).defs from
      congrArg CE.Comp.defs hP] at hr
    rw [hr] at h; exact h
  obtain ⟨x', h1, h2, _⟩ := Pkg19CustomElements03.attr_sets_prop P O x name s d hd hs
    (O.bool s.isSome) (by unfold toProp; simp only [Option.bind_some, hty]; rfl)
  rw [hdn] at h2
  exact ⟨x', h1, h2⟩

/-- **ce.compile.boolean-inference**, the attributes of an element that is connected: after the
    microtasks the new instance has the prop `n` with the value `true`, in its props record and in what
    its DOM shows, whatever the value of the attribute and whether or not `n` is declared. -/
theorem inferred_connect {y : XCtx} {gs : List PlacedGroup} {id : String} {hmr : Bool}
    {fallback : String → Option V} {cfg : Config Js} {p : ConfigProp}
    (hp : cfg.props.find? (·.name == n) = some p) (ht : p.type = none)
    (hb : BoolInitial y.x.runes (scriptRoots gs .instanceScript) (scriptRoots gs .moduleScript)
      (snippetNames y.x.c) n)
    (P : PComp V) (hP : P.toComp = (modOf y gs id hmr fallback).comp cfg) (O : Oracle V)
    (L : DefinedLaws O) (x x' : PHost V) (hi : x.h.inst = none) (hq : x.h.queue = [])
    (hs : settleP P O (connectP x) = .ok x') (q : String × String)
    (hf : x.h.attrs.find? (fun r => propNameL P.low P.defs r.1 == propNameL P.low P.defs q.1) = some q)
    (hn : propNameL P.low P.defs q.1 = n) (hst : getAttr n x.h.data = none) :
    HasProp P O x' n (O.bool true) := by
  obtain ⟨v, h1, h2⟩ := Pkg19CustomElements03.connect_attribute P O L x x' hi hq hs q hf (by rw [hn]; exact hst)
  rw [hn] at h1 h2
  have h := ((type_inferred y gs id hmr fallback cfg n p hp).1 ht).1.mpr hb
  rw [show P.defs = ((modOf y gs id hmr fallback).comp cfg).defs from congrArg CE.Comp.defs hP] at h1
  unfold toProp at h1
  rw [h] at h1
  cases h1
  exact h2

end SvelteElements.Pkg19CustomElements02
