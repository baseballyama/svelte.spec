/-
  Annex D.5 (SvelteStatic), package 06-props-01: the scopes that a path crosses (`chainOf`) are the
  scopes of the scope analysis (`walk`, SvelteStatic/EsScope.lean, sec-scope-tree).

  "The innermost enclosing scope is the instance scope" of props.early.placement is `chainOf rest = []`
  in `PropsPosition`. `analyze_chain` proves, for every tree, that each reference of the analysis
  occurs in the tree and that its scope chain is `chainOf` of its path followed by the scope in which
  the statements occur; `runeCall_scope` states it for the name of a rune call. So the condition is
  that the reference `$props` is resolved from the scope of the script itself.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-placement).
-/
import SvelteStatic.Pkg06Props01Call
import SvelteStatic.ModRunesWalk

namespace SvelteStatic.Pkg06Props01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-- A reference of the walk of `e` is one of the walk of a smaller node of `e`, in the scopes that
    the path of that node crosses. -/
def Step (e : Es) (ch : List ScopeId) (x : Ref) : Prop :=
  ∃ y q m c, At [e] y q ∧ sizeOf y < sizeOf e ∧ x ∈ refs (walk m c y) ∧ c.chain = chainFrom ch q

/-- The conclusion for one reference: it occurs in `e`, with the scope chain of its path. -/
def Placed (e : Es) (ch : List ScopeId) (x : Ref) : Prop :=
  ∃ q, At [e] (.ident x.name x.sp) q ∧ x.ctx.chain = chainFrom ch q

theorem mem_walkList {m : Es.Mode} {c : Es.Ctx} {x : Ref} :
    ∀ {es : List Es}, x ∈ refs (walkList m c es) →
      ∃ (i : Nat) (y : Es), es[i]? = some y ∧ x ∈ refs (walk m c y)
  | [], h => by simp [walkList, refs] at h
  | e :: es, h => by
    rw [walkList, refs_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, e, rfl, h⟩
    · obtain ⟨i, y, hi, hy⟩ := mem_walkList h
      exact ⟨i + 1, y, hi, hy⟩

theorem step_one {e y : Es} {i : Nat} {m : Es.Mode} {c : Es.Ctx} {ch : List ScopeId} {x : Ref}
    (hi : (Unified.children e)[i]? = some y) (hc : c.chain = chainStep ⟨e, i⟩ ch)
    (h : x ∈ refs (walk m c y)) : Step e ch x :=
  ⟨y, [⟨e, i⟩], m, c, .kid (.root (List.mem_singleton_self _)) hi,
    sizeOf_lt_of_mem_children (List.mem_of_getElem? hi), h, hc⟩

theorem step_list {e : Es} {es pre post : List Es} {m : Es.Mode} {c : Es.Ctx} {ch : List ScopeId}
    {x : Ref} (he : Unified.children e = pre ++ es ++ post)
    (hc : ∀ i, i < es.length → c.chain = chainStep ⟨e, pre.length + i⟩ ch)
    (h : x ∈ refs (walkList m c es)) : Step e ch x := by
  obtain ⟨i, y, hi, hy⟩ := mem_walkList h
  have hl : i < es.length := (List.getElem?_eq_some_iff.mp hi).1
  refine step_one (i := pre.length + i) ?_ (hc i hl) hy
  rw [he, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hl]
  exact hi

theorem refs_nil_of {α : Type} (l : List α) (f : α → List Item) (h : ∀ a, refs (f a) = []) :
    refs (l.flatMap f) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, refs_append, h, ih]; rfl

theorem step_decls {k : VarKind} {c : Es.Ctx} {x : Ref} {ds : List Es} {sp : Span} :
    ∀ (ds' pre : List Es), ds = pre ++ ds' → x ∈ refs (walkDecls k c ds') →
      Step (.varDecl k ds sp) c.chain x
  | [], _, _, h => by simp [walkDecls, refs] at h
  | d :: ds', pre, he, h => by
    have hd : (Unified.children (.varDecl k ds sp))[pre.length]? = some d := by
      simp [Unified.children, he]
    have hrec : x ∈ refs (walkDecls k c ds') → Step (.varDecl k ds sp) c.chain x :=
      step_decls ds' (pre ++ [d]) (by simp [he])
    have hsz := sizeOf_lt_of_mem_children (List.mem_of_getElem? hd)
    have hat : At [.varDecl k ds sp] d [⟨.varDecl k ds sp, pre.length⟩] :=
      .kid (.root (List.mem_singleton_self _)) hd
    cases d with
    | declarator t i dsp =>
      simp only [walkDecls, refs_append, List.mem_append] at h
      rcases h with (h | h) | h
      · refine ⟨t, _, _, c, .kid (i := 0) hat rfl, ?_, h, rfl⟩
        have := sizeOf_lt_of_mem_children (c := t) (e := .declarator t i dsp) (by simp [Unified.children])
        omega
      · obtain ⟨j, y, hj, hy⟩ := mem_walkList h
        have hm : (Unified.children (.declarator t i dsp))[j + 1]? = some y := hj
        refine ⟨y, _, _, c, .kid hat hm, ?_, hy, rfl⟩
        have := sizeOf_lt_of_mem_children (List.mem_of_getElem? hm)
        omega
      · exact hrec h
    | _ =>
      simp only [walkDecls, refs_append, List.mem_append] at h
      rcases h with h | h
      · exact ⟨_, _, _, c, hat, hsz, h, rfl⟩
      · exact hrec h

theorem step_walk (m : Es.Mode) (c : Es.Ctx) (e : Es) (x : Ref) (h : x ∈ refs (walk m c e)) :
    Placed e c.chain x ∨ Step e c.chain x := by
  cases e with
  | ident n sp =>
    left
    refine ⟨[], .root ?_, ?_⟩ <;> cases m <;> simp_all [walk, refs, chainFrom]
  | leaf _ _ => cases m <;> simp [walk, refs] at h
  | lit _ _ => cases m <;> simp [walk, refs] at h
  | node t ks sp =>
    right
    cases m <;> simp only [walk] at h <;> first
      | (simp [refs] at h; done)
      | exact step_list (pre := []) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h
  | call f args o sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · exact step_one (i := 0) rfl rfl h
         · exact step_list (pre := [f]) (post := []) (by simp [Unified.children])
             (fun _ _ => by split <;> rfl) h)
  | new f args sp =>
    right
    have h0 : refs (if isClassExpr f then [Item.newClass sp c] else []) = [] := by
      split <;> simp [refs]
    cases m <;> simp only [walk, refs_append, h0, List.nil_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · exact step_one (i := 0) rfl rfl h
         · exact step_list (pre := [f]) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h)
  | member o p k sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · exact step_one (i := 0) rfl rfl h
         · exact step_list (pre := [o]) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h)
  | assign op t v sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · split at h <;> exact step_one (i := 0) rfl rfl h
         · exact step_one (i := 1) rfl rfl h)
  | update t sp =>
    right
    cases m <;> simp only [walk] at h <;> first
      | (simp [refs] at h; done)
      | exact step_one (i := 0) rfl rfl h
  | await a sp =>
    right
    have h0 : refs (awaitItems sp c) = [] := by
      unfold awaitItems; split
      · split <;> simp [refs]
      · simp [refs]
    cases m <;> simp only [walk, refs_append, h0, List.nil_append] at h <;> first
      | (simp [refs] at h; done)
      | exact step_one (i := 0) rfl rfl h
  | func k name params body eb sp =>
    right
    by_cases hd : ∃ f i, m = .decl f i
    · obtain ⟨f, i, rfl⟩ := hd; simp [walk, refs] at h
    · have h0 : ∀ g : Ident → List Item, (∀ a, refs (g a) = []) → refs (name.flatMap g) = [] :=
        fun g hg => refs_nil_of _ _ hg
      have h : x ∈ refs (walkList (.decl .parameter [])
            (((if k == .expression && !name.isEmpty then c.push ⟨sp, .fnName⟩ else c).enterFn sp
              (k == .arrow)).push ⟨sp, .fnParams⟩) params) ∨
          x ∈ refs (walkList .expr ((((if k == .expression && !name.isEmpty then
            c.push ⟨sp, .fnName⟩ else c).enterFn sp (k == .arrow)).push ⟨sp, .fnParams⟩).enter
              ⟨sp, .fnBody⟩ (k == .arrow) eb) body) := by
        cases m <;> first
          | exact absurd ⟨_, _, rfl⟩ hd
          | (simp only [walk, refs_append, List.mem_append] at h
             rw [h0 _ (fun a => by (repeat' split) <;> simp [refs])] at h
             simpa using h)
      rcases h with h | h
      · refine step_list (pre := []) (post := body) (by simp [Unified.children]) (fun i hi => ?_) h
        simp only [chainStep, scopesOf, List.length_nil, Nat.zero_add, hi, ↓reduceIte, Es.Ctx.push,
          Es.Ctx.enterFn]
        split <;> rfl
      · refine step_list (pre := params) (post := []) (by simp [Unified.children]) (fun i hi => ?_) h
        have : ¬ params.length + i < params.length := by omega
        simp only [chainStep, scopesOf, this, ↓reduceIte, Es.Ctx.push, Es.Ctx.enterFn, Es.Ctx.enter]
        split <;> rfl
  | cls decl name sup ms sp =>
    right
    by_cases hd : ∃ f i, m = .decl f i
    · obtain ⟨f, i, rfl⟩ := hd; simp [walk, refs] at h
    · have h0 : ∀ g : Ident → List Item, (∀ a, refs (g a) = []) → refs (name.flatMap g) = [] :=
        fun g hg => refs_nil_of _ _ hg
      have h : x ∈ refs (walkList .expr ((if !decl && !name.isEmpty then
            c.push ⟨sp, .classScope⟩ else c).push ⟨sp, .classBody⟩) sup) ∨
          x ∈ refs (walkList .expr ((if !decl && !name.isEmpty then
            c.push ⟨sp, .classScope⟩ else c).push ⟨sp, .classBody⟩) ms) := by
        have h1 : refs [Item.classNode decl ms sp c] = [] := rfl
        cases m <;> first
          | exact absurd ⟨_, _, rfl⟩ hd
          | (simp only [walk, refs_append, List.mem_append, h1] at h
             rw [h0 _ (fun a => by (repeat' split) <;> simp [refs])] at h
             simpa using h)
      have hc : ∀ i, ((if !decl && !name.isEmpty then
            c.push ⟨sp, .classScope⟩ else c).push ⟨sp, .classBody⟩).chain =
          chainStep ⟨.cls decl name sup ms sp, i⟩ c.chain := by
        intro i
        simp only [chainStep, scopesOf, Es.Ctx.push]
        split <;> rfl
      rcases h with h | h
      · exact step_list (pre := []) (post := ms) (by simp [Unified.children]) (fun i _ => hc _) h
      · exact step_list (pre := sup) (post := []) (by simp [Unified.children]) (fun i _ => hc _) h
  | field s k ke v sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · exact step_list (pre := []) (post := v) (by simp [Unified.children]) (fun _ _ => rfl) h
         · exact step_list (pre := ke) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h)
  | method kd s k ke f sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · exact step_list (pre := []) (post := [f]) (by simp [Unified.children]) (fun _ _ => rfl) h
         · exact step_one (i := ke.length) (by simp [Unified.children]) rfl h)
  | staticBlock b sp =>
    right
    cases m <;> simp only [walk] at h <;> first
      | (simp [refs] at h; done)
      | exact step_list (pre := []) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h
  | objectPat ps sp =>
    right
    cases m <;> simp only [walk, Es.Mode.base] at h <;>
      exact step_list (pre := []) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h
  | arrayPat ps sp =>
    right
    cases m <;> simp only [walk, Es.Mode.base] at h <;>
      exact step_list (pre := []) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h
  | property ke v sp =>
    right
    simp only [walk, refs_append, List.mem_append] at h
    rcases h with h | h
    · exact step_list (pre := []) (post := [v]) (by simp [Unified.children]) (fun _ _ => rfl) h
    · exact step_one (i := ke.length) (by simp [Unified.children]) rfl h
  | defaultVal t v sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;>
      (rcases h with h | h
       · exact step_one (i := 0) rfl (by rfl) h
       · exact step_one (i := 1) rfl (by rfl) h)
  | rest a sp =>
    right
    simp only [walk] at h
    exact step_one (i := 0) rfl rfl h
  | varDecl k ds sp =>
    right
    cases m <;> simp only [walk] at h <;> first
      | (simp [refs] at h; done)
      | exact step_decls ds [] rfl h
  | declarator t i sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · exact step_one (i := 0) rfl rfl h
         · exact step_list (pre := [t]) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h)
  | block b sp =>
    right
    cases m <;> simp only [walk] at h <;> first
      | (simp [refs] at h; done)
      | exact step_list (pre := []) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h
  | forStmt hd b sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · exact step_list (pre := []) (post := [b]) (by simp [Unified.children]) (fun _ _ => rfl) h
         · exact step_one (i := hd.length) (by simp [Unified.children]) rfl h)
  | forInOf aw l r b sp =>
    right
    have h0 : refs (if aw then [Item.await sp c true] else []) = [] := by split <;> simp [refs]
    cases m <;> simp only [walk, refs_append, h0, List.nil_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with (h | h) | h
         · exact step_one (i := 0) rfl rfl h
         · exact step_one (i := 1) rfl rfl h
         · exact step_one (i := 2) rfl rfl h)
  | catchClause ps b sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · exact step_list (pre := []) (post := b) (by simp [Unified.children]) (fun _ _ => rfl) h
         · exact step_list (pre := ps) (post := []) (by simp [Unified.children]) (fun _ _ => rfl) h)
  | switchStmt d cs sp =>
    right
    cases m <;> simp only [walk, refs_append, List.mem_append] at h <;> first
      | (simp [refs] at h; done)
      | (rcases h with h | h
         · exact step_one (i := 0) rfl rfl h
         · refine step_list (pre := [d]) (post := []) (by simp [Unified.children]) (fun i _ => ?_) h
           have : [d].length + i ≠ 0 := by simp
           simp only [chainStep, scopesOf, this, ↓reduceIte]; rfl)
  | labeled dl b sp =>
    right
    have h0 : refs (if dl then [Item.label sp] else []) = [] := by split <;> simp [refs]
    cases m <;> simp only [walk, refs_append, h0, List.nil_append] at h <;> first
      | (simp [refs] at h; done)
      | (refine step_one (i := 0) rfl ?_ h
         unfold Es.Ctx.label
         cases dl
         · rfl
         · simp only [chainStep, Bool.true_and]; split <;> rfl)
  | importDecl src specs im sp =>
    exfalso
    have h0 : ∀ l : List (Ident × Bool), refs (l.map (fun (i, t) =>
        Item.decl i.name i.span (if t then .typeImport else .import_) c [])) = [] := by
      intro l; simp [refs]
    cases m <;> simp only [walk, h0] at h <;> simp [refs] at h
  | exportNamed ls sp =>
    left
    have key : x ∈ refs (ls.flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) → Placed (.exportNamed ls sp) c.chain x := by
      intro h
      obtain ⟨it, hit, hx⟩ := List.mem_filterMap.mp h
      obtain ⟨y, hy, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
      cases y with
      | ident n s =>
        simp only [List.mem_singleton] at hit
        subst hit
        cases hx
        exact ⟨[⟨_, i⟩], .kid (.root (List.mem_singleton_self _)) hi, rfl⟩
      | _ => simp at hit
    cases m <;> simp only [walk] at h <;> first
      | (simp [refs] at h; done)
      | exact key h

/-- **The scope chain of a reference is the chain of its path** (sec-scope-tree items 4 and 6): every
    reference that the scope analysis records in a tree occurs there, and the scopes from it outward
    are those that `scopesOf` gives for its ancestors. -/
theorem walk_chain (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx) (x : Ref), x ∈ refs (walk m c e) →
    Placed e c.chain x := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c x h
    rcases step_walk m c e x h with h | ⟨y, q, m', c', hat, hsz, hx, hc⟩
    · exact h
    · obtain ⟨q', hat', hc'⟩ := ih y hsz m' c' x hx
      exact ⟨q' ++ q, At.trans hat hat', by rw [hc', hc, chainFrom_append]⟩

/-- **The scopes of `chainOf` are those of the scope analysis** (sec-scope-tree): for the statements of
    a script, every reference of `analyze` occurs in the trees with a path `q`, and its scope chain
    is `chainOf q` followed by the scope in which the statements occur. -/
theorem analyze_chain (roots : List Es) (x : Ref) (h : x ∈ refs (analyze roots)) :
    ∃ q, At roots (.ident x.name x.sp) q ∧ x.ctx.chain = chainOf q ++ [outerScope] := by
  obtain ⟨i, r, hr, hx⟩ := mem_walkList h
  obtain ⟨q, hq, hc⟩ := walk_chain r _ _ x hx
  refine ⟨q, at_mono (fun y hy => ?_) hq, hc.trans (chainFrom_outer q)⟩
  rw [List.mem_singleton.mp hy]; exact List.mem_of_getElem? hr

/-- **The innermost scope of a rune call** (props.early.placement, props.id.early.placement:
    "whose innermost enclosing scope is the instance scope"): in well-formed trees, the reference of
    the scope analysis at the name of a rune call with the path `path` has the scope chain
    `chainOf path` followed by the scope of the statements. So `chainOf path = []` exactly when the
    analysis resolves the name of the call from the scope of the script itself. -/
theorem runeCall_scope {env : PEnv} {gs : List PlacedGroup} (hwf : TreesWF (toGroups gs))
    {g : PlacedGroup} (hg : g ∈ gs) {r : Rune} {s : Span} {args : List Es} {path : List PathStep}
    (h : RuneCall env g r s args path) {x : Ref} (hx : x ∈ refs (analyze g.roots)) (hs : x.sp = s) :
    x.ctx.chain = chainOf path ++ [outerScope] ∧ (chainOf path = [] ↔ x.ctx.chain = [outerScope]) := by
  obtain ⟨f, o, sp, hf, n, hc, -⟩ := h
  obtain ⟨q, hq, hi⟩ := callee_ident hf hc
  obtain ⟨q', hi', hch⟩ := analyze_chain _ _ hx
  rw [hs] at hi'
  obtain ⟨t, ht, hit⟩ := at_single hi
  obtain ⟨t', ht', hit'⟩ := at_single hi'
  have hnd : (gs.flatMap (fun g => nameSpansL g.roots)).Nodup := by
    have := hwf.1
    rwa [toGroups, List.flatMap_map] at this
  have hnd := flatMap_part hnd hg
  rw [nameSpansL_eq] at hnd
  have htt := flatMap_same hnd ht ht' (at_name hit) (at_name hit')
  subst htt
  obtain ⟨-, rfl⟩ := at_ident_unique t (flatMap_part hnd ht) hit hit'
  have hq0 : chainOf (q ++ ⟨.call f args o sp, 0⟩ :: path) = chainOf path := by
    rcases hq with rfl | ⟨p, msp, rfl⟩ <;> rfl
  rw [hq0] at hch
  refine ⟨hch, ?_⟩
  rw [hch]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    have := congrArg List.length h
    simp at this
    exact this

end SvelteStatic.Pkg06Props01
