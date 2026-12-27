/-
  Annex D.5 (SvelteStatic), work package 00-front-16: the check of one component with two answers to
  "does white space follow the `{` of this tag" (notation.tests.whitespace-insignificant, `block_unexpected_character`,
  sec-blocks-syntax).

  * `unifiedLate_congr`: when the early error applies to no construct of the component under either
    answer, the diagnostics are the same;
  * `unifiedLate_brace`: when it applies to a construct, the check reports it, and the component is
    rejected.
-/
import SvelteStatic.Pkg00Front16Check

set_option linter.unusedVariables false

namespace SvelteStatic.Pkg00Front16

open SvelteCore

/-- **The early error of white space after `{`** for one node (if.opening-whitespace,
    each.opening-whitespace, key.opening-whitespace, await.opening-whitespace, snippet.opening-whitespace,
    render.special.opening-whitespace): `sab` says where white space follows the `{`. The rule applies to
    `{#each}` and `{@render}` in both modes, and to the other tags in runes mode. -/
def braceErr (sab : Span → Bool) (runes : Bool) : Node → Bool
  | .ifBlock b => runes && b.branches.any (fun br => sab br.span)
  | .eachBlock b => sab b.span
  | .awaitBlock b => runes && (sab b.span || [b.thenClause, b.catchClause].any (fun
      | some cl => cl.pattern.isSome && !cl.inOpeningTag && sab cl.span
      | none => false))
  | .keyBlock b => runes && sab b.span
  | .snippetBlock b => runes && sab b.span
  | .renderTag t => sab t.span
  | .htmlTag t => runes && sab t.span
  | .debugTag t => runes && sab t.span
  | .constTag t => runes && sab t.span
  | _ => false

/-- What `fragmentDiags` says about one node besides the white space after `{`. -/
def otherDiags (x : Ctx) (v : FragVisit) (n : Node) (i : Nat) : List Diagnostic :=
  match n with
  | .element e => x.elementDiags v (x.nodeIgnores v i) e
  | .eachBlock b => if isKeyedEachBlock x.syn b.key b.index && b.context.isNone then [diag .each_key_without_as b.span] else []
  | .constTag t => if Ctx.constAllowed v.kind && !Ctx.inSlotOrTitle v.ancestors then [] else
      [diag .const_tag_invalid_placement t.span]
  | _ => []

/-- `block.empty` of a fragment (sec-blocks). -/
def emptyDiags (x : Ctx) (v : FragVisit) : List Diagnostic :=
  match v.kind.isClause, v.nodes with
  | true, [.text t] =>
    if t.raw.toList.all isJsWhitespace then
      Ctx.warn (v.ignores.flatMap (Ctx.ignoreCodes x.runes)) .block_empty t.span
    else []
  | _, _ => []

/-- `fragmentDiags` in these parts. -/
theorem fragmentDiags_eq (sab : Span → Bool) (ac : List XDiagnostic) (x : Ctx) (v : FragVisit) :
    W.SvelteStatic.Ctx.fragmentDiags sab ac x v =
      v.nodes.zipIdx.flatMap (fun p =>
        (if braceErr sab x.runes p.1 then [diag .block_unexpected_character (nodeSpan p.1)] else []) ++
          otherDiags x v p.1 p.2) ++ emptyDiags x v := by
  unfold W.SvelteStatic.Ctx.fragmentDiags
  dsimp only
  congr 1
  congr 1
  funext ⟨n, i⟩
  cases n <;> simp only [braceErr, otherDiags, nodeSpan, List.append_nil, Bool.false_eq_true, ite_false, List.nil_append] <;> rfl

theorem flatMapCongr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- No construct of the visited fragments has the early error. -/
def NoBrace (sab : Span → Bool) (x : Ctx) : Prop :=
  ∀ v ∈ x.visits, ∀ n ∈ v.nodes, braceErr sab x.runes n = false

theorem template_congr {s t : Span → Bool} {a b : List XDiagnostic} {x : Ctx} (hs : NoBrace s x) (ht : NoBrace t x) :
    W.SvelteStatic.Ctx.checkTemplate s a x = W.SvelteStatic.Ctx.checkTemplate t b x := by
  unfold W.SvelteStatic.Ctx.checkTemplate
  congr 1
  refine flatMapCongr fun v hv => ?_
  rw [fragmentDiags_eq, fragmentDiags_eq]
  congr 1
  refine flatMapCongr fun p hp => ?_
  have hm : p.1 ∈ v.nodes := List.fst_mem_of_mem_zipIdx hp
  rw [hs v hv _ hm, ht v hv _ hm]

theorem base_congr {s t : Span → Bool} {a b : List XDiagnostic} {x : Ctx} (hs : NoBrace s x) (ht : NoBrace t x) :
    W.SvelteStatic.Ctx.base s a x = W.SvelteStatic.Ctx.base t b x := by
  unfold W.SvelteStatic.Ctx.base
  rw [template_congr (b := b) hs ht]

theorem template_filter (s t : Span → Bool) (a b : List XDiagnostic) (x : Ctx) (p : Diagnostic → Bool)
    (hp : ∀ v ∈ x.visits, ∀ n ∈ v.nodes, p (diag .block_unexpected_character (nodeSpan n)) = false) :
    (W.SvelteStatic.Ctx.checkTemplate s a x).filter p = (W.SvelteStatic.Ctx.checkTemplate t b x).filter p := by
  unfold W.SvelteStatic.Ctx.checkTemplate
  rw [List.filter_append, List.filter_append]
  congr 1
  rw [List.filter_flatMap, List.filter_flatMap]
  refine flatMapCongr fun v hv => ?_
  rw [fragmentDiags_eq, fragmentDiags_eq, List.filter_append, List.filter_append]
  congr 1
  rw [List.filter_flatMap, List.filter_flatMap]
  refine flatMapCongr fun q hq => ?_
  have hm : q.1 ∈ v.nodes := List.fst_mem_of_mem_zipIdx hq
  rw [List.filter_append, List.filter_append]
  congr 1
  have h0 := hp v hv _ hm
  split <;> split <;> simp [h0]

theorem base_filter (s t : Span → Bool) (a b : List XDiagnostic) (x : Ctx) (p : Diagnostic → Bool)
    (hp : ∀ v ∈ x.visits, ∀ n ∈ v.nodes, p (diag .block_unexpected_character (nodeSpan n)) = false) :
    (W.SvelteStatic.Ctx.base s a x).filter p = (W.SvelteStatic.Ctx.base t b x).filter p := by
  unfold W.SvelteStatic.Ctx.base
  simp only [List.filter_append]
  rw [template_filter s t a b x p hp]

/-- The name of a class expression and a node of the template are at different places
    (scope.dollar.class-expression): the names are inside of the scripts and expressions. -/
def ClassApart (x : Ctx) : Prop :=
  ∀ r ∈ x.classRefs, ∀ v ∈ x.visits, ∀ n ∈ v.nodes, nodeSpan n ≠ r.ref.span

theorem classNames_congr (s t : Span → Bool) (a b : List XDiagnostic) {x : Ctx} (h : ClassApart x) :
    W.SvelteStatic.Ctx.checkClassNames s a x = W.SvelteStatic.Ctx.checkClassNames t b x := by
  unfold W.SvelteStatic.Ctx.checkClassNames
  refine flatMapCongr fun r hr => ?_
  unfold Ctx.classNameDiags
  rw [base_filter s t a b (x.withRef r)]
  intro v hv n hn
  have := h r hr v hv n hn
  simp [diag, this]

/-- The two contexts of the unified check: that of `check`, and that of `lateDiags` with the references
    in the scopes of sec-let-directive-scoping. -/
def lateCtx (u : Unified.UInput) (c : Component) : Ctx :=
  slotCtx (Unified.uSyn u.groups u.syntax) (Unified.uSt u.groups u.syntax u.static)
    (CheckOptions.ofCompile u.compileOptions) c

/-- **The diagnostics do not depend on the white space after `{`** when the early error applies to no
    construct (sec-blocks-syntax, notation.tests.whitespace-insignificant). -/
theorem unifiedLate_congr {s t : Span → Bool} (a : List XDiagnostic) {u : Unified.UInput} {c : Component}
    (hs : NoBrace s (u.ctx c)) (ht : NoBrace t (u.ctx c))
    (h1 : ClassApart (u.ctx c)) (h2 : ClassApart (lateCtx u c)) :
    W.SvelteStatic.unifiedLate s a u c = W.SvelteStatic.unifiedLate t a u c := by
  have hs' : NoBrace s (lateCtx u c) := hs
  have ht' : NoBrace t (lateCtx u c) := ht
  have e1 : W.SvelteStatic.check s a (Unified.uSyn u.groups u.syntax) (Unified.uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c =
      W.SvelteStatic.check t a (Unified.uSyn u.groups u.syntax) (Unified.uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c := by
    unfold W.SvelteStatic.check
    dsimp only
    rw [show mkCtx _ _ _ c = u.ctx c from rfl, base_congr hs ht, classNames_congr s t a a h1]
  have e2 : W.SvelteStatic.Pkg03Scoping04.checkCtx s a (lateCtx u c) =
      W.SvelteStatic.Pkg03Scoping04.checkCtx t a (lateCtx u c) := by
    unfold W.SvelteStatic.Pkg03Scoping04.checkCtx
    rw [base_congr hs' ht', classNames_congr s t a a h2]
  have e3 : ∀ y, W.SvelteStatic.XCtx.rules s a y = W.SvelteStatic.XCtx.rules t a y := fun _ => rfl
  unfold lateCtx at e2
  simp only [W.SvelteStatic.unifiedLate, W.SvelteStatic.Unified.checkUnifiedFull,
    W.SvelteStatic.Unified.checkUnified, W.SvelteStatic.checkAll, W.SvelteStatic.lateDiags, e1, e2, e3]

/-! ## The early error is reported -/

theorem suppressed_bue (x : Ctx) (sp : Span) : x.suppressed (diag .block_unexpected_character sp) = false := by
  have : (diag .block_unexpected_character sp).severity = .error := rfl
  simp [Ctx.suppressed, this]

/-- **A construct with white space after its `{` where the early error forbids it is reported**
    (`block_unexpected_character`), so the component is rejected (sec-blocks-syntax). -/
theorem unifiedLate_brace {s : Span → Bool} (a : List XDiagnostic) {u : Unified.UInput} {c : Component}
    (h : ¬ NoBrace s (u.ctx c)) :
    ∃ sp, (⟨.base .block_unexpected_character, sp⟩ : Unified.UDiag) ∈ W.SvelteStatic.unifiedLate s a u c := by
  simp only [NoBrace, Classical.not_forall] at h
  obtain ⟨v, hv, n, hn, h⟩ := h
  have h : braceErr s (u.ctx c).runes n = true := by simpa using h
  refine ⟨nodeSpan n, ?_⟩
  have h1 : diag .block_unexpected_character (nodeSpan n) ∈ W.SvelteStatic.Ctx.checkTemplate s a (u.ctx c) := by
    unfold W.SvelteStatic.Ctx.checkTemplate
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, ?_⟩)
    rw [fragmentDiags_eq]
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hn
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(n, i), ?_, ?_⟩)
    · rw [List.mem_zipIdx_iff_getElem?]; simp [he, hi]
    · simp [h]
  have h2 : diag .block_unexpected_character (nodeSpan n) ∈ W.SvelteStatic.Ctx.base s a (u.ctx c) := by
    unfold W.SvelteStatic.Ctx.base
    simp only [List.mem_append]
    simp [h1]
  have h3 : diag .block_unexpected_character (nodeSpan n) ∈ W.SvelteStatic.check s a
      (Unified.uSyn u.groups u.syntax) (Unified.uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c := by
    unfold W.SvelteStatic.check
    exact List.mem_filter.mpr ⟨List.mem_append_left _ h2, by rw [suppressed_bue]; rfl⟩
  have h4 : XDiagnostic.ofBase (diag .block_unexpected_character (nodeSpan n)) ∈ W.SvelteStatic.checkAll s a
      (Unified.uSyn u.groups u.syntax) (Unified.uSt u.groups u.syntax u.static) u.codes u.compileOptions
      u.filtered c := by
    unfold W.SvelteStatic.checkAll
    refine List.mem_filter.mpr ⟨?_, rfl⟩
    have h5 := List.mem_append_left (bs := (W.SvelteStatic.XCtx.rules s a ⟨u.ctx c, u.codes, u.compileOptions⟩).filter
      (fun d => !(d.severity == .warning && ((u.ctx c).scriptIgnoreCodes d.span).contains d.code.name)))
      (List.mem_map.mpr ⟨_, h3, rfl⟩ : XDiagnostic.ofBase (diag .block_unexpected_character (nodeSpan n)) ∈ _)
    split
    · exact List.mem_filter.mpr ⟨h5, by simp [XDiagnostic.ofBase, diag]; decide⟩
    · exact h5
  unfold W.SvelteStatic.unifiedLate
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, ?_⟩)
  case refine_2 => show (!uLateCode (.base .block_unexpected_character)) = true; decide
  unfold W.SvelteStatic.Unified.checkUnifiedFull W.SvelteStatic.Unified.checkUnified
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  exact List.mem_map.mpr ⟨_, h4, rfl⟩

end SvelteStatic.Pkg00Front16
