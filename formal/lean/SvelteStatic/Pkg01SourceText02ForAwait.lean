/-
  Annex D.3 (SvelteStatic), package 01-source-text-02: `for await` statements in the syntax tree of a
  JavaScript fragment (source.tla.for-await), stated on the constructors of the tree and proved equal
  to what the scope analysis records and the oracle of the unified check answers
  (`JsStatic.forAwait`).

  `ForAwaitIn` says that a tree contains a `for await` statement that no function contains.
  `forAwait_iff` is for `for await` what `topLevelAwait_iff` (Pkg01SourceText01Read.lean) is for
  `await` expressions.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode-errors).
-/
import SvelteStatic.Pkg01SourceText01Mode

namespace SvelteStatic.Pkg01SourceText02

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows
open SvelteStatic.Pkg01SourceText01

/-- `ForAwaitIn e s` (source.tla.for-await): the `for await` statement with the span `s` is in the
    tree `e`, and no function node of `e` contains it, stated on the constructors, as `AwaitIn` for
    `await` expressions. -/
inductive ForAwaitIn : Es → Span → Prop
  | here {l r b : Es} {sp : Span} : ForAwaitIn (.forInOf true l r b sp) sp
  | child {c e : Es} {s : Span} : isFunc e = false → c ∈ children e → ForAwaitIn c s → ForAwaitIn e s

/-- The span of a node that is a `for await` statement (source.tla.for-await). -/
def forHere : Es → List Span
  | .forInOf true _ _ _ sp => [sp]
  | _ => []

/-- The `for await` statements of a node that no function node contains (source.tla.for-await). -/
def forSpans (e : Es) : List Span :=
  if isFunc e then [] else
    forHere e ++ (children e).attach.flatMap (fun ⟨c, _⟩ => forSpans c)
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals (apply sizeOf_lt_of_mem_children; assumption)

theorem mem_forHere {e : Es} {s : Span} :
    s ∈ forHere e ↔ ∃ l r b, e = .forInOf true l r b s := by
  unfold forHere
  split
  · simp [eq_comm]
  · rename_i h
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨l, r, b, rfl⟩
    exact h _ _ _ _ rfl

/-- `forSpans` computes `ForAwaitIn` (source.tla.for-await). -/
theorem mem_forSpans_iff (e : Es) (s : Span) : s ∈ forSpans e ↔ ForAwaitIn e s := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    rw [forSpans]
    by_cases hf : isFunc e = true
    · simp only [hf, ↓reduceIte, List.not_mem_nil, false_iff]
      intro h
      cases h with
      | here => simp [isFunc] at hf
      | child h1 _ _ => rw [hf] at h1; cases h1
    · have hf' : isFunc e = false := by simpa using hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      rw [List.mem_append, List.mem_flatMap]
      constructor
      · rintro (h | ⟨⟨c, hc⟩, _, hs⟩)
        · obtain ⟨l, r, b, rfl⟩ := mem_forHere.mp h
          exact .here
        · exact .child hf' hc ((ih c (sizeOf_lt_of_mem_children hc)).mp hs)
      · intro h
        cases h with
        | here => exact Or.inl (mem_forHere.mpr ⟨_, _, _, rfl⟩)
        | child _ hc hs =>
          exact Or.inr ⟨⟨_, hc⟩, List.mem_attach _ _, (ih _ (sizeOf_lt_of_mem_children hc)).mpr hs⟩

/-- The analysis records a `for await` statement itself exactly for that node
    (source.tla.for-await). -/
theorem own_forAwait {m : Es.Mode} {c c' : Es.Ctx} {e : Es} {sp : Span}
    (h : Item.await sp c' true ∈ own m c e) :
    c' = c ∧ posOf m = .eval ∧ ∃ l r b, e = .forInOf true l r b sp := by
  cases e
  case ident => cases m <;> simp [own, walk] at h
  case await a sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;>
      rcases awaitItems_mem h with h | ⟨f, h⟩ <;> cases h
  case func k name ps body eb sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;>
      (obtain ⟨_, _, _, _, _, h⟩ := fnNameItems_decl h; cases h)
  case cls decl name sup ms sp' =>
    cases m
    case decl => simp [own] at h
    all_goals
      simp only [own, List.mem_append, List.mem_flatMap, List.mem_singleton, reduceCtorEq,
        or_false] at h
      obtain ⟨i, _, h⟩ := h
      split at h <;> simp at h
  case new => cases m <;> simp only [own, List.not_mem_nil] at h <;> split at h <;> simp at h
  case forInOf a l r b sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;> split at h <;>
      simp only [List.mem_singleton, List.not_mem_nil, Item.await.injEq] at h <;>
      (obtain ⟨rfl, rfl, -⟩ := h; subst a; exact ⟨rfl, rfl, _, _, _, rfl⟩)
  case labeled => cases m <;> simp only [own, List.not_mem_nil] at h <;> split at h <;> simp at h
  case importDecl => cases m <;> simp [own, walk] at h
  case exportNamed =>
    cases m
    case decl => simp [own] at h
    all_goals
      simp only [own, walk, List.mem_flatMap] at h
      obtain ⟨k, _, h⟩ := h
      split at h <;> simp at h
  all_goals cases m <;> simp [own] at h

/-- `ForAwaitIn` along the children of the analysis (source.tla.for-await). -/
inductive ForK : Pos → Es → Span → Prop
  | here {l r b : Es} {sp : Span} : ForK .eval (.forInOf true l r b sp) sp
  | inside {p q : Pos} {e k : Es} {ns : List String} {sp : Span} :
      (q, ns, k) ∈ kids p e → inBody q e = false → ForK q k sp → ForK p e sp

theorem fns_suffix (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx) {sp : Span} {c' : Es.Ctx},
    Item.await sp c' true ∈ walk m c e → c.fns.length ≤ c'.fns.length := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c sp c' hit
    rcases (walk_split m c e _).mp hit with h | ⟨s, hs, h⟩
    · rw [(own_forAwait h).1]; exact Nat.le_refl _
    · obtain ⟨ns, hk, hi⟩ := (steps_match m c e).1 s hs
      have := ih s.2.2 (kids_lt hk) s.1 s.2.1 h
      cases hb : inBody (posOf s.1) e with
      | false => rw [← hi.same hb]; exact this
      | true => obtain ⟨x, hx, _⟩ := hi.body hb; rw [hx] at this; simp at this; omega

/-- The `for await` statements that the analysis records outside function bodies are those of
    `ForK` (source.tla.for-await). -/
theorem recorded_forAwait (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx) {sp : Span},
    (∃ c', Item.await sp c' true ∈ walk m c e ∧ c'.fns = c.fns) → ForK (posOf m) e sp := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    rintro m c sp ⟨c', hit, hf⟩
    rcases (walk_split m c e _).mp hit with h | ⟨s, hs, h⟩
    · obtain ⟨_, hp, l, r, b, rfl⟩ := own_forAwait h
      rw [hp]; exact .here
    · obtain ⟨ns, hk, hi⟩ := (steps_match m c e).1 s hs
      cases hb : inBody (posOf s.1) e with
      | false =>
        exact .inside hk hb (ih s.2.2 (kids_lt hk) s.1 s.2.1 ⟨c', h, by rw [hf, hi.same hb]⟩)
      | true =>
        obtain ⟨x, hx, _⟩ := hi.body hb
        have := fns_suffix _ _ _ h
        rw [hx, hf, List.length_cons] at this; omega

/-- The other direction of `recorded_forAwait` (source.tla.for-await). -/
theorem forAwait_recorded {p : Pos} {e : Es} {sp : Span} (h : ForK p e sp) :
    ∀ (m : Es.Mode) (c : Es.Ctx), posOf m = p →
      ∃ c', Item.await sp c' true ∈ walk m c e ∧ c'.fns = c.fns := by
  induction h with
  | here =>
    intro m c hm
    refine ⟨c, (walk_split m c _ _).mpr (.inl ?_), rfl⟩
    cases m <;> simp only [posOf, reduceCtorEq] at hm <;> exact List.mem_cons_self
  | inside hk hb _ ih =>
    intro m c hm
    subst hm
    obtain ⟨s, hs, hp, he, hi⟩ := (steps_match m c _).2 _ hk
    obtain ⟨c', hit, hf⟩ := ih s.1 s.2.1 hp
    exact ⟨c', (walk_split m c _ _).mpr (.inr ⟨s, hs, by rw [he]; exact hit⟩),
      by rw [hf, hi.same hb]⟩

/-- A `for await` statement does not occur in a binding pattern of a legal tree, and it is a child
    of the analysis wherever it is a child of the node (source.tla.for-await). -/
theorem forInOf_kid {a : Bool} {p : Pos} {e l r b : Es} {f : Bool} {sp : Span}
    (hl : legal a p e = true) (hf : isFunc e = false) (hx : .forInOf f l r b sp ∈ children e) :
    ∃ q ns, (q, ns, Es.forInOf f l r b sp) ∈ kids p e := by
  rcases child_kid hl hf hx with h | ⟨_, hy⟩
  · exact h
  · have hn := (legal_node hl).1
    cases p with
    | bind =>
      cases e <;> simp only [nodeOk, Bool.false_eq_true] at hn <;>
        simp only [children, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      case objectPat => exact ⟨_, _, mem_binds hx⟩
      case arrayPat => exact ⟨_, _, mem_binds hx⟩
      case property =>
        rcases hx with hx | rfl
        · exact ⟨_, _, List.mem_append_left _ (mem_evals hx)⟩
        · exact ⟨.bind, [], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
      case defaultVal =>
        rcases hx with rfl | rfl
        · exact ⟨.bind, [], by simp [kids]⟩
        · exact ⟨.eval, [], by simp [kids]⟩
      case rest => subst hx; exact ⟨.bind, [], by simp [kids]⟩
    | eval =>
      cases e
      case func => simp [isFunc] at hf
      case varDecl k ds s =>
        simp only [children] at hx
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
        simp only [children] at hx
        simp only [nodeOk, List.all_eq_true, Bool.and_eq_true] at hn
        have := (hn _ hx).1
        simp [isIdent] at this
      all_goals exact ⟨_, _, mem_evals hx⟩

/-- The part of the syntax that the statements about `for await` need (source.tla.for-await): the
    span of a `for await` statement is not empty; the parameters of a function and the body of a
    class static block contain none outside the functions in them, since a parameter is a pattern
    and since ECMA-262 15.7.1 does not allow `await` in a static block. The command of this package
    evaluates it. -/
def forOk (e : Es) : Bool :=
  (nodes e).all (fun
    | .func _ _ ps _ _ _ => ps.all (fun p => (forSpans p).isEmpty)
    | .staticBlock b _ => b.all (fun p => (forSpans p).isEmpty)
    | .forInOf true _ _ _ sp => decide (sp.start < sp.stop)
    | _ => true)

theorem forOk_sub {e x : Es} (h : forOk e = true) (hs : Sub x e) : forOk x = true := by
  unfold forOk at *
  rw [List.all_eq_true] at *
  intro y hy
  exact h y ((mem_nodes_iff _ _).mpr (((mem_nodes_iff _ _).mp hy).trans hs))

theorem forOk_params {k : FnKind} {name : List Ident} {ps body : List Es} {eb : Bool} {s : Span}
    (h : forOk (.func k name ps body eb s) = true) {p : Es} (hp : p ∈ ps) (sp : Span) :
    ¬ForAwaitIn p sp := by
  intro hf
  unfold forOk at h
  rw [List.all_eq_true] at h
  have h1 := h _ ((mem_nodes_iff _ _).mpr (.refl _))
  simp only [List.all_eq_true, List.isEmpty_iff] at h1
  have := (mem_forSpans_iff _ _).mpr hf
  rw [h1 _ hp] at this; cases this

theorem forOk_static {body : List Es} {s : Span}
    (h : forOk (.staticBlock body s) = true) {p : Es} (hp : p ∈ body) (sp : Span) :
    ¬ForAwaitIn p sp := by
  intro hf
  unfold forOk at h
  rw [List.all_eq_true] at h
  have h1 := h _ ((mem_nodes_iff _ _).mpr (.refl _))
  simp only [List.all_eq_true, List.isEmpty_iff] at h1
  have := (mem_forSpans_iff _ _).mpr hf
  rw [h1 _ hp] at this; cases this

theorem kids_sub {p q : Pos} {ns : List String} {e k : Es} (h : (q, ns, k) ∈ kids p e) :
    Sub k e := by
  by_cases hf : isFunc e = true
  · cases e <;> simp only [isFunc, Bool.false_eq_true] at hf
    cases p with
    | bind => simp [kids] at h
    | eval =>
      simp only [kids, List.mem_append, List.mem_map, Prod.mk.injEq] at h
      refine .child ?_ (.refl _)
      simp only [children, List.mem_append]
      rcases h with ⟨x, hx, -, -, rfl⟩ | ⟨x, hx, -, -, rfl⟩
      · exact .inl hx
      · exact .inr hx
  · rcases kid_child h (by simpa using hf) with h | ⟨d, hd, _, h⟩
    · exact .child h (.refl _)
    · exact .child hd (.child h (.refl _))

/-- In a legal tree, `ForK` is `ForAwaitIn`: a `for await` statement that no function contains
    (source.tla.for-await). -/
theorem forK_iff (e : Es) : ∀ (a : Bool) (p : Pos) (sp : Span), legal a p e = true →
    forOk e = true → (ForK p e sp ↔ ForAwaitIn e sp) := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro a p sp hl ho
    constructor
    · intro h
      cases h with
      | here => exact .here
      | inside hk hb hs =>
        rename_i q k ns
        have hlk := (legal_kid hl hk).2
        have hok := forOk_sub ho (kids_sub hk)
        have hw := (ih k (kids_lt hk) _ q sp hlk hok).mp hs
        have hf : isFunc e = false := by
          cases e <;> try rfl
          rename_i fk name ps body eb s
          exfalso
          cases p with
          | bind => simp [kids] at hk
          | eval =>
            simp only [kids, List.mem_append, List.mem_map, Prod.mk.injEq] at hk
            rcases hk with ⟨x, hx, -, -, rfl⟩ | ⟨x, hx, rfl, -, -⟩
            · exact forOk_params ho hx _ hw
            · simp [inBody] at hb
        rcases kid_child hk hf with hc | ⟨d, hd, hfd, hc⟩
        · exact .child hf hc hw
        · exact .child hf hd (.child hfd hc hw)
    · intro h
      have go : ∀ {q : Pos} {ns : List String} {k : Es}, (q, ns, k) ∈ kids p e →
          isFunc e = false → ForAwaitIn k sp → ForK p e sp := by
        intro q ns k hk hf hw
        have hlk := (legal_kid hl hk).2
        have hs := (ih k (kids_lt hk) _ q sp hlk (forOk_sub ho (kids_sub hk))).mpr hw
        refine .inside hk ?_ hs
        cases e <;> try rfl
        · simp [isFunc] at hf
        · rcases kid_child hk hf with hc | ⟨d, hd, hfd, hc⟩
          · exact absurd hw (forOk_static ho hc _)
          · exact absurd (.child hfd hc hw) (forOk_static ho hd _)
      cases h with
      | here =>
        cases p with
        | eval => exact .here
        | bind => have := (legal_node hl).1; simp [nodeOk] at this
      | child hf hc hw =>
        cases hw with
        | here =>
          obtain ⟨q, ns, hk⟩ := forInOf_kid hl hf hc
          exact go hk hf .here
        | child hf' hc' hw' =>
          rcases child_kid hl hf hc with ⟨q, ns, hk⟩ | ⟨_, hy⟩
          · exact go hk hf (.child hf' hc' hw')
          · obtain ⟨q, hk⟩ := hy _ hc'
            exact go hk hf hw'

/-! ## The answer of the oracle -/

/-- Where the analysis records a `for await` statement of a tree (source.tla.for-await), as
    `spot_in` for the occurrences: its span is in the span of the tree, and the function bodies of
    its context are too. -/
theorem for_in (e : Es) : ∀ (a : Bool) (m : Es.Mode) (c : Es.Ctx) {sp : Span}
    {c' : Es.Ctx}, legal a (posOf m) e = true → Item.await sp c' true ∈ walk m c e →
      within e.span sp = true ∧
        ∃ l, c'.fns = l ++ c.fns ∧ ∀ x ∈ l, within e.span x.sp = true := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro a m c sp c' hl hit
    rcases (walk_split m c e _).mp hit with h | ⟨s, hs, h⟩
    · obtain ⟨rfl, _, l, r, b, rfl⟩ := own_forAwait h
      exact ⟨within_self _, [], rfl, by simp⟩
    · obtain ⟨ns, hk, hi⟩ := (steps_match m c e).1 s hs
      obtain ⟨hw, hl'⟩ := legal_kid hl hk
      obtain ⟨h1, ⟨l2, hf, hfs⟩⟩ := ih s.2.2 (kids_lt hk) _ s.1 s.2.1 hl' h
      refine ⟨within_trans hw h1, ?_⟩
      cases hb : inBody (posOf s.1) e with
      | false => exact ⟨l2, by rw [hf, hi.same hb], fun x hx => within_trans hw (hfs x hx)⟩
      | true =>
        obtain ⟨x0, hx0, hsp⟩ := hi.body hb
        refine ⟨l2 ++ [x0], by rw [hf, hx0]; simp, ?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact within_trans hw (hfs x hx)
        · cases List.mem_singleton.mp hx; rw [hsp]; exact within_self _

/-- A `for await` statement that the analysis records is a node of the tree
    (source.tla.for-await). -/
theorem recorded_sub (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx) {sp : Span} {c' : Es.Ctx},
    Item.await sp c' true ∈ walk m c e → ∃ l r b, Sub (.forInOf true l r b sp) e := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c sp c' hit
    rcases (walk_split m c e _).mp hit with h | ⟨s, hs, h⟩
    · obtain ⟨_, _, l, r, b, rfl⟩ := own_forAwait h
      exact ⟨l, r, b, .refl _⟩
    · obtain ⟨ns, hk, _⟩ := (steps_match m c e).1 s hs
      obtain ⟨l, r, b, h'⟩ := ih s.2.2 (kids_lt hk) s.1 s.2.1 h
      exact ⟨l, r, b, h'.trans (kids_sub hk)⟩

/-- A recorded `for await` statement of a tree with `forOk` is not empty (source.tla.for-await). -/
theorem recorded_pos {e : Es} {m : Es.Mode} {c c' : Es.Ctx} {sp : Span} (ho : forOk e = true)
    (h : Item.await sp c' true ∈ walk m c e) : sp.start < sp.stop := by
  obtain ⟨l, r, b, hs⟩ := recorded_sub e m c h
  have := forOk_sub ho hs
  unfold forOk at this
  rw [List.all_eq_true] at this
  simpa using this _ ((mem_nodes_iff _ _).mpr (.refl _))

/-- The `for await` entries of the derived table (sec-annex-d-static-es). -/
def forTable (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) : List FragKey :=
  s.forAwaits.filter (fun e => !(groupAt gs e.span).isSome) ++
    t.fragments.filterMap (fun e => (groupAt gs e.span).bind (fun g =>
      if fragAwait (analyze g.roots) e.span true then some ⟨e.kind, e.span⟩ else none))

theorem uSt_forAwait (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (f : Js) :
    (uSt gs t s).forAwait f =
      (forTable gs t s).any (fun e => e.kind == f.kind && e.span == f.span) := by
  have h : (deriveStatic (analysed (toGroups gs)) t s).forAwaits = forTable gs t s := by
    unfold deriveStatic forTable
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

/-- What the statements about `for await` need besides `Ready` (source.tla.for-await): `forOk` for
    every tree, and no `for await` recorded for a fragment without trees (an empty parameter
    list). Decidable; the command of this package evaluates it. -/
def ForReady (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (c : Component) : Prop :=
  (gs.all (fun g => g.roots.all forOk) &&
    (fragOccs (uSt gs t s) c).all (fun f => (groupAt gs f.js.span).isSome ||
      !(uSt gs t s).forAwait f.js)) = true

theorem ForReady.trees {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : ForReady gs t s c) : ∀ g ∈ gs, ∀ r ∈ g.roots, forOk r = true := by
  unfold ForReady at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1

theorem ForReady.uncovered {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable}
    {c : Component} (h : ForReady gs t s c) {f : FragOcc} (hf : f ∈ fragOccs (uSt gs t s) c)
    (hg : groupAt gs f.js.span = none) : (uSt gs t s).forAwait f.js = false := by
  unfold ForReady at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 f hf
  rw [hg] at this
  simpa using this

/-- **`for await` on the syntax trees** (source.tla.for-await): the oracle of the unified check
    answers that a fragment of the component has a `for await` statement outside functions exactly
    when a syntax tree of the fragment contains a `for await` statement that no function node of
    the tree contains. -/
theorem forAwait_iff {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) (h2 : ForReady gs t s c) {f : FragOcc}
    (hf : f ∈ fragOccs (uSt gs t s) c) :
    (uSt gs t s).forAwait f.js = true ↔ ∃ r ∈ treesAt gs f.js, ∃ sp, ForAwaitIn r sp := by
  unfold treesAt
  cases hg : groupAt gs f.js.span with
  | none => simp [h2.uncovered hf hg]
  | some g =>
    obtain ⟨ht, hr⟩ := readOk_covered (h.frag hf) hg
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨hem, hek, hes⟩ := fragment?_some he
    have hfa : (uSt gs t s).forAwait f.js = true ↔
        fragAwait (analyze g.roots) f.js.span true = true := by
      rw [uSt_forAwait, List.any_eq_true]
      constructor
      · rintro ⟨x, hx, hk⟩
        rw [Bool.and_eq_true] at hk
        have hs := span_eq_of_beq hk.2
        unfold forTable at hx
        rcases List.mem_append.mp hx with hx | hx
        · have := (List.mem_filter.mp hx).2
          rw [hs, hg] at this
          simp at this
        · obtain ⟨e', _, he'⟩ := List.mem_filterMap.mp hx
          cases hge : groupAt gs e'.span with
          | none => rw [hge] at he'; cases he'
          | some g' =>
            rw [hge] at he'
            simp only [Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq] at he'
            obtain ⟨ha, rfl⟩ := he'
            simp only at hs
            rw [hs, hg] at hge
            cases hge
            rw [← hs]; exact ha
      · intro ha
        refine ⟨⟨e.kind, e.span⟩, List.mem_append_right _ (List.mem_filterMap.mpr ⟨e, hem, ?_⟩), ?_⟩
        · rw [hes, hg]
          simp [ha]
        · simp [hek, hes]
    rw [hfa]
    unfold fragAwait
    rw [List.any_eq_true]
    constructor
    · rintro ⟨it, hit, hp⟩
      split at hp
      · rename_i sp ctx fa
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hp
        obtain ⟨⟨rfl, hw⟩, hfn⟩ := hp
        obtain ⟨r, hrm, hi⟩ := mem_analyze.mp hit
        have hlr := h.legal g (groupAt_mem hg) r hrm
        have hor := h2.trees g (groupAt_mem hg) r hrm
        obtain ⟨hin, l, hl, hls⟩ := for_in r true .expr Es.Ctx.root hlr hi
        have hpos := recorded_pos hor hi
        have hrw : within f.js.span r.span = true := by
          rcases hr r hrm with hrr | hrr
          · exact hrr
          · rw [within_iff] at hin hw
            simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at hrr
            omega
        have : ctx.fns = [] := by
          have e1 : ctx.fns = l := hl.trans (List.append_nil _)
          unfold fnsIn at hfn
          rw [e1] at hfn ⊢
          rwa [List.filter_eq_self.mpr (fun x hx => within_trans hrw (hls x hx))] at hfn
        exact ⟨r, List.mem_filter.mpr ⟨hrm, hrw⟩, sp,
          (forK_iff r true .eval sp hlr hor).mp (recorded_forAwait r .expr Es.Ctx.root ⟨ctx, hi, this⟩)⟩
      · cases hp
    · rintro ⟨r, hrm, sp, ha⟩
      obtain ⟨hrm, hrw⟩ := List.mem_filter.mp hrm
      have hlr := h.legal g (groupAt_mem hg) r hrm
      have hor := h2.trees g (groupAt_mem hg) r hrm
      obtain ⟨ctx, hi, hfn⟩ := forAwait_recorded ((forK_iff r true .eval sp hlr hor).mpr ha) .expr
        Es.Ctx.root rfl
      refine ⟨_, mem_analyze.mpr ⟨r, hrm, hi⟩, ?_⟩
      have hw := within_trans hrw (for_in r true .expr Es.Ctx.root hlr hi).1
      simp [hw, fnsIn, hfn, Ctx.root]

end SvelteStatic.Pkg01SourceText02
