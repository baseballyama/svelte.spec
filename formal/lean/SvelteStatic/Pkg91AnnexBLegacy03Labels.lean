/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-03: the statements labelled `$` on the syntax
  trees (legacy.reactive.invalid-placement, sec-legacy-reactive-declarations).

  The scope analysis records an item for a statement labelled `$` (`Es.Item.label`), and
  `JsStatic.dollarLabels` of the unified check reads these items. `label_walked` says that in a
  legal tree the recorded labels are exactly the nodes `Es.labeled true` of the tree, at any depth
  (in blocks, functions, classes, default values, ...), and `dollar_iff` gives the answer of the
  oracle for a fragment of a component as a relation on the trees (`LabelIn`).
-/
import SvelteStatic.Pkg01SourceText01Mode

namespace SvelteStatic.Pkg91AnnexBLegacy03

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows SvelteStatic.Pkg01SourceText01

/-- What a node records about labels itself: only a statement labelled `$` records its span. -/
theorem own_label {m : Es.Mode} {c : Es.Ctx} {e : Es} {sp : Span} (h : Item.label sp ∈ own m c e) :
    ∃ body, e = .labeled true body sp := by
  cases e
  case labeled d body s =>
    cases d <;> cases m <;> simp only [own, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
      List.mem_singleton, Item.label.injEq] at h <;> subst h <;> exact ⟨_, rfl⟩
  case ident n s => cases m <;> simp [own, walk] at h
  case importDecl s specs im s' =>
    cases m <;> simp only [own, walk, List.not_mem_nil] at h
    all_goals first | exact h.elim | skip
    all_goals
      repeat' split at h
      all_goals simp at h
  case exportNamed ls s =>
    cases m <;> simp only [own, walk, List.not_mem_nil] at h
    all_goals first | exact h.elim | skip
    all_goals
      simp only [List.mem_flatMap] at h
      obtain ⟨x, _, h⟩ := h
      cases x <;> simp at h
  case func k name ps body eb s =>
    cases m <;> simp only [own, fnNameItems, List.not_mem_nil, List.mem_flatMap] at h
    all_goals first | exact h.elim | skip
    all_goals
      obtain ⟨i, _, h⟩ := h
      repeat' split at h
      all_goals simp at h
  case await a s =>
    cases m <;> simp only [own, awaitItems, List.not_mem_nil] at h
    all_goals first | exact h.elim | skip
    all_goals
      simp only [List.mem_cons] at h
      repeat' split at h
      all_goals simp at h
  case cls decl name sup ms s =>
    cases m <;> simp only [own, List.not_mem_nil, List.mem_append, List.mem_flatMap] at h
    all_goals first | exact h.elim | skip
    all_goals
      rcases h with ⟨i, _, h⟩ | h
      · split at h <;> simp at h
      · simp at h
  all_goals
    cases m <;> simp only [own, List.not_mem_nil] at h
    all_goals first | exact h.elim | skip
    all_goals
      repeat' split at h
      all_goals simp at h

/-- A child of a node that is walked is a part of the node. -/
theorem kid_sub {p q : Pos} {ns : List String} {e k x : Es} (h : (q, ns, k) ∈ kids p e)
    (hx : Sub x k) : Sub x e := by
  cases hf : isFunc e with
  | false =>
    rcases kid_child h hf with h | ⟨d, hd, _, h⟩
    · exact .child h hx
    · exact .child hd (.child h hx)
  | true =>
    cases e <;> simp only [isFunc, Bool.false_eq_true] at hf
    cases p <;> simp only [kids, List.not_mem_nil, List.mem_append, List.mem_map,
      Prod.mk.injEq] at h
    rcases h with ⟨y, hy, -, -, rfl⟩ | ⟨y, hy, -, -, rfl⟩
    · exact .child (List.mem_append_left _ hy) hx
    · exact .child (List.mem_append_right _ hy) hx

/-- A recorded label is a statement labelled `$` of the tree. -/
theorem label_sub (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx) {sp : Span},
    Item.label sp ∈ walk m c e → ∃ body, Sub (.labeled true body sp) e := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c sp hit
    rcases (walk_split m c e _).mp hit with h | ⟨s, hs, h⟩
    · obtain ⟨body, rfl⟩ := own_label h
      exact ⟨body, .refl _⟩
    · obtain ⟨ns, hk, _⟩ := (steps_match m c e).1 s hs
      obtain ⟨body, hb⟩ := ih s.2.2 (kids_lt hk) s.1 s.2.1 h
      exact ⟨body, kid_sub hk hb⟩

/-- In a legal tree a labelled statement that is a child of a node is walked. -/
theorem labeled_kid {a : Bool} {p : Pos} {e : Es} {d : Bool} {body : Es} {sp : Span}
    (hl : legal a p e = true) (hx : .labeled d body sp ∈ children e) :
    ∃ q ns, (q, ns, .labeled d body sp) ∈ kids p e := by
  cases hf : isFunc e with
  | true =>
    cases e <;> simp only [isFunc, Bool.false_eq_true] at hf
    cases p
    · rcases List.mem_append.mp hx with h | h
      · exact ⟨_, _, List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)⟩
      · exact ⟨_, _, List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)⟩
    · have := (legal_node hl).1; simp [nodeOk] at this
  | false =>
    rcases child_kid hl hf hx with h | ⟨_, h⟩
    · exact h
    · cases p with
      | bind =>
        have hn := (legal_node hl).1
        cases e <;> simp only [nodeOk, Bool.false_eq_true] at hn
        case ident => simp [children] at hx
        case objectPat => exact ⟨_, _, mem_binds hx⟩
        case arrayPat => exact ⟨_, _, mem_binds hx⟩
        case property =>
          simp only [children, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | rfl
          · exact ⟨_, _, List.mem_append_left _ (mem_evals hx)⟩
          · exact ⟨.bind, [], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
        case defaultVal =>
          simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨.bind, [], by simp [kids]⟩
          · exact ⟨.eval, [], by simp [kids]⟩
        case rest =>
          simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; exact ⟨.bind, [], by simp [kids]⟩
      | eval =>
        cases e
        case func => simp [isFunc] at hf
        case varDecl k ds s =>
          exact ⟨.eval, [], List.mem_flatMap.mpr ⟨_, hx, List.mem_singleton.mpr rfl⟩⟩
        case declarator =>
          simp only [children, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨.bind, [], List.mem_cons_self⟩
          · exact ⟨.eval, [], List.mem_cons_of_mem _ (mem_evals hx)⟩
        case catchClause =>
          simp only [children, List.mem_append] at hx
          rcases hx with hx | hx
          · exact ⟨.bind, [], List.mem_append_left _ (mem_binds hx)⟩
          · exact ⟨.eval, [], List.mem_append_right _ (mem_evals hx)⟩
        case exportNamed ls s =>
          have hn := (legal_node hl).1
          simp only [nodeOk, List.all_eq_true, Bool.and_eq_true] at hn
          have := (hn _ hx).1
          simp [isIdent] at this
        all_goals exact ⟨_, _, mem_evals hx⟩

/-- In a legal tree every statement labelled `$` is recorded. -/
theorem sub_label {body : Es} {sp : Span} (e : Es) : ∀ {a : Bool} {p : Pos},
    legal a p e = true → Sub (.labeled true body sp) e → ∀ (m : Es.Mode) (c : Es.Ctx), posOf m = p →
      Item.label sp ∈ walk m c e := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro a p hl hs m c hm
    have step : ∀ {q : Pos} {ns : List String} {k : Es}, (q, ns, k) ∈ kids p e →
        Sub (.labeled true body sp) k → Item.label sp ∈ walk m c e := by
      intro q ns k hk hsk
      subst hm
      obtain ⟨s, hs, hp, he, _⟩ := (steps_match m c e).2 _ hk
      refine (walk_split m c e _).mpr (.inr ⟨s, hs, ?_⟩)
      rw [he]
      exact ih k (kids_lt hk) (legal_kid hl hk).2 hsk s.1 s.2.1 hp
    cases hs with
    | refl =>
      refine (walk_split m c _ _).mpr (.inl ?_)
      subst hm
      cases m <;> simp only [posOf] at hl
      case decl => have := (legal_node hl).1; simp [nodeOk] at this
      all_goals simp [own]
    | @child _ k hk hsk =>
      cases hf : isFunc e with
      | true =>
        cases e <;> simp only [isFunc, Bool.false_eq_true] at hf
        cases p
        · rcases List.mem_append.mp hk with h | h
          · exact step (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)) hsk
          · exact step (List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)) hsk
        · have := (legal_node hl).1; simp [nodeOk] at this
      | false =>
        rcases child_kid hl hf hk with ⟨q, ns, h⟩ | ⟨_, h⟩
        · exact step h hsk
        · cases hsk with
          | refl =>
            obtain ⟨q, ns, h⟩ := labeled_kid hl hk
            exact step h (.refl _)
          | child hy hsy =>
            obtain ⟨q, h⟩ := h _ hy
            exact step h hsy

/-- **The labels `$` that the scope analysis records are the statements labelled `$` of the tree**
    (legacy.reactive.invalid-placement): at every depth, and none is missed. -/
theorem label_walked {e : Es} (hl : legal true .eval e = true) (sp : Span) :
    Item.label sp ∈ walk .expr Es.Ctx.root e ↔ ∃ body, Sub (.labeled true body sp) e :=
  ⟨label_sub e _ _, fun ⟨_, h⟩ => sub_label e hl h _ _ rfl⟩

/-- `LabelIn gs f sp` (legacy.reactive.invalid-placement): in a syntax tree of the group that covers
    the fragment `f`, a statement labelled `$` has the span `sp`, which lies in `f` and is not
    `f` itself. For a statement of a script this is a label below the top level of the script. -/
def LabelIn (gs : List PlacedGroup) (f : Js) (sp : Span) : Prop :=
  ∃ g, groupAt gs f.span = some g ∧ ∃ r ∈ g.roots, ∃ body, Sub (.labeled true body sp) r ∧
    within f.span sp = true ∧ sp ≠ f.span

/-- The labels of the derived table (sec-annex-d-static-es). -/
def labelTable (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) : List LabelEntry :=
  s.labels.filter (fun e => !(groupAt gs e.span).isSome) ++
    t.fragments.filterMap (fun e => (groupAt gs e.span).bind (fun g =>
      let ns := fragLabels (analyze g.roots) e.span
      if ns.isEmpty then none else some ⟨e.kind, e.span, ns⟩))

theorem uSt_labels (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (f : Js) :
    (uSt gs t s).dollarLabels f = ((labelTable gs t s).find?
      (fun e => e.kind == f.kind && e.span == f.span)).elim [] (·.labels) := by
  have h : (deriveStatic (analysed (toGroups gs)) t s).labels = labelTable gs t s := by
    unfold deriveStatic labelTable
    simp only [groupFor_eq, Option.isSome_map, Option.map_map]
    congr 1
    rw [List.filterMap_filterMap, List.filterMap_filter]
    congr 1
    funext e
    cases groupAt gs e.span with
    | none => rfl
    | some g => rfl
  unfold uSt StaticTable.toJsStatic
  simp only [h]

theorem labels_covered {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {f : Js}
    {g : PlacedGroup} (hg : groupAt gs f.span = some g) (ht : (t.fragment? f).isSome = true) :
    (uSt gs t s).dollarLabels f = fragLabels (analyze g.roots) f.span := by
  rw [uSt_labels]
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨hm0, hk0, hs0⟩ := fragment?_some he0
  cases hf : (labelTable gs t s).find? (fun e => e.kind == f.kind && e.span == f.span) with
  | some b =>
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [Bool.and_eq_true] at hp
    have hs := span_eq_of_beq hp.2
    unfold labelTable at hm
    rcases List.mem_append.mp hm with hm | hm
    · have := (List.mem_filter.mp hm).2
      rw [hs, hg] at this
      simp at this
    · obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hm
      cases hge : groupAt gs e.span with
      | none => rw [hge] at he; cases he
      | some g' =>
        rw [hge] at he
        simp only [Option.bind_some] at he
        split at he
        · cases he
        · cases he
          simp only at hs
          rw [hs, hg] at hge
          cases hge
          simp [hs]
  | none =>
    simp only [Option.elim]
    cases hn : (fragLabels (analyze g.roots) f.span) with
    | nil => rfl
    | cons a l =>
      exfalso
      rw [List.find?_eq_none] at hf
      refine hf ⟨e0.kind, e0.span, fragLabels (analyze g.roots) e0.span⟩ ?_ ?_
      · refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨e0, hm0, ?_⟩)
        rw [hs0, hg]
        simp [hn]
      · simp [hk0, hs0]

/-- The inputs fit together also for the labels: `Ready` (every tree is legal and the trees
    describe every fragment), and the table lists no label for a fragment that no tree covers (an
    empty parameter list). The command evaluates it on every input. -/
def Fit (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (c : Component) : Prop :=
  Ready gs t s c ∧ ∀ f ∈ fragOccs (uSt gs t s) c, groupAt gs f.js.span = none →
    (uSt gs t s).dollarLabels f.js = []

/-- **The labels of a fragment on the syntax trees** (legacy.reactive.invalid-placement). -/
theorem dollar_iff {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Fit gs t s c) {f : FragOcc} (hf : f ∈ fragOccs (uSt gs t s) c) (sp : Span) :
    sp ∈ (uSt gs t s).dollarLabels f.js ↔ LabelIn gs f.js sp := by
  unfold LabelIn
  cases hg : groupAt gs f.js.span with
  | none => simp [h.2 f hf hg]
  | some g =>
    rw [labels_covered hg (readOk_covered (h.1.frag hf) hg).1]
    unfold fragLabels
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨it, hit, hp⟩
      cases it <;> simp only [reduceCtorEq] at hp
      rename_i s'
      rw [Option.ite_none_right_eq_some] at hp
      obtain ⟨hw, he⟩ := hp
      cases he
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
      obtain ⟨r, hr, hi⟩ := mem_analyze.mp hit
      obtain ⟨body, hb⟩ := (label_walked (h.1.legal g (groupAt_mem hg) r hr) sp).mp hi
      exact ⟨g, rfl, r, hr, body, hb, hw.1, hw.2⟩
    · rintro ⟨g', hg', r, hr, body, hb, hw, hne⟩
      cases hg'
      refine ⟨_, mem_analyze.mpr ⟨r, hr,
        (label_walked (h.1.legal g (groupAt_mem hg) r hr) sp).mpr ⟨body, hb⟩⟩, ?_⟩
      simp [hw, hne]

end SvelteStatic.Pkg91AnnexBLegacy03
